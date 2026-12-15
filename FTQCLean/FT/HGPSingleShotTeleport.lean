/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPolylogBlocks
import FTQCLean.FT.SingleShotBlocksLogical

/-!
# Gate teleportation steps as block-linear gates

Gottesman's constant-overhead scheme performs logical gates by teleportation through freshly
prepared ancilla blocks: a block is prepared, transversal CNOTs couple it to the data blocks, and
the data blocks are measured and then reused. The error-tracking theorems of
`FTQCLean.FT.HGPSingleShotOverheadMeas` and `FTQCLean.FT.HGPSingleShotPolylogBlocks` allow,
between rounds, any block-linear gate `blin M` on the `X` errors and `blin Mᵀ` on the `Z` errors,
where every row of `M` has at most `a` and every column at most `d` nonzero entries. The true
action of an invertible gate on `Z` errors is `blin (M⁻¹)ᵀ`, so the `Z` model `blin Mᵀ` is exact
for involutions `M * M = 1`, and for the resets below, which clear both sectors of the fresh
blocks. This file shows that the elementary steps of gate teleportation, as a sequence of CNOT
layers and resets, are such gates with `a = d = 2`:

* `resetSetMat I` clears the error of the blocks `I` (a fresh ancilla block; its preparation noise
  enters as faults of the next round). It is diagonal, symmetric, of row and column degree `1`,
  and for one block it is `SingleShotBlocks.resetMat` of `FTQCLean.FT.SingleShotMeasure`.
* `cnotLayerMat P` is a layer of transversal CNOTs along disjoint pairs `P` (`IsCnotLayer P`).
  It adds the error of each control to its target, has row and column degree `2`, is an
  involution (`cnotLayerMat_mul_self`, so the `Z` model is exact), and its transpose is the layer
  with controls and targets swapped (the `Z` sector sees reversed CNOTs).
* The row (column) degrees of a product are at most the products of the row (column) degrees, so
  several steps can be merged into one gate step.
* `teleMat x y = resetSetMat {x} * cnotMat x y` moves the data of block `x` into block `y` and
  resets `x` for reuse; it has row and column degree `2`. It is not an involution, so the `Z`
  model of the error-tracking theorems is not exact for it as a single step: a teleportation is
  run as two consecutive steps, the CNOT layer `cnotMat x y` and then the reset `resetSetMat {x}`.

So every circuit whose gate steps are CNOT layers and resets (`TeleStep`), with noisy transversal
measurements, fails with probability at most `ε` at constant overhead and polylogarithmic block
size.

## Main statements

* `SingleShotBlocks.blin_resetSetMat`, `SingleShotBlocks.resetSetMat_row_le`,
  `SingleShotBlocks.resetSetMat_col_le`.
* `SingleShotBlocks.blin_cnotLayerMat_target`, `SingleShotBlocks.cnotLayerMat_mul_self`,
  `SingleShotBlocks.cnotLayerMat_transpose`,
  `SingleShotBlocks.cnotLayerMat_row_le`, `SingleShotBlocks.cnotLayerMat_col_le`.
* `SingleShotBlocks.card_row_mul_le`, `SingleShotBlocks.card_col_mul_le`.
* `SingleShotBlocks.blin_teleMat_target`, `SingleShotBlocks.teleMat_row_le`,
  `SingleShotBlocks.teleMat_col_le`.
* `SingleShotCSSFamily.polylog_blocks_teleport`: the architecture runs teleportation circuits,
  for any `SingleShotCSSFamily`.
* `SingleShotCSS.exists_css_polylog_blocks_teleport`: its instance on the Gallager family.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–6;
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, arXiv:1808.03821, Theorem 1.
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace SingleShotBlocks

variable {β Q R : Type*}

/-! ### Degrees of products -/

/-- The nonzero entries of row `i` of `M * N` lie in the rows of `N` indexed by the nonzero
entries of row `i` of `M`: row degrees multiply. -/
theorem card_row_mul_le [Fintype β] [NonUnitalNonAssocSemiring R] [DecidableEq R]
    {M N : Matrix β β R} {a a' : ℕ}
    (hM : ∀ i, #(univ.filter fun j => M i j ≠ 0) ≤ a)
    (hN : ∀ i, #(univ.filter fun j => N i j ≠ 0) ≤ a') (i : β) :
    #(univ.filter fun k => (M * N) i k ≠ 0) ≤ a * a' := by
  classical
  refine (card_le_card (t := (univ.filter fun j => M i j ≠ 0).biUnion
    fun j => univ.filter fun k => N j k ≠ 0) fun k hk => ?_).trans ?_
  · rw [mem_filter, Matrix.mul_apply] at hk
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hk.2
    exact mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hj⟩,
      mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul hj⟩⟩
  · exact (card_biUnion_le_card_mul _ _ _ fun j _ => hN j).trans
      (Nat.mul_le_mul_right _ (hM i))

/-- Column degrees of a product multiply. -/
theorem card_col_mul_le [Fintype β] [NonUnitalNonAssocSemiring R] [DecidableEq R]
    {M N : Matrix β β R} {d d' : ℕ}
    (hM : ∀ j, #(univ.filter fun i => M i j ≠ 0) ≤ d)
    (hN : ∀ j, #(univ.filter fun i => N i j ≠ 0) ≤ d') (k : β) :
    #(univ.filter fun i => (M * N) i k ≠ 0) ≤ d * d' := by
  classical
  refine (card_le_card (t := (univ.filter fun j => N j k ≠ 0).biUnion
    fun j => univ.filter fun i => M i j ≠ 0) fun i hi => ?_).trans ?_
  · rw [mem_filter, Matrix.mul_apply] at hi
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hi.2
    exact mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul hj⟩,
      mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hj⟩⟩
  · rw [mul_comm d]
    exact (card_biUnion_le_card_mul _ _ _ fun j _ => hM j).trans
      (Nat.mul_le_mul_right _ (hN k))

/-- The output `(i, q)` of `blin M` only depends on row `i` of `M`. -/
theorem blin_congr_row [Fintype β] {M N : Matrix β β F2} {i : β} (h : ∀ j, M i j = N i j)
    (u : β × Q → F2) (q : Q) : blin M u (i, q) = blin N u (i, q) :=
  sum_congr rfl fun j _ => by rw [h j]

/-! ### Resetting blocks -/

/-- Resetting the blocks `I`: the diagonal matrix with `0` on `I` and `1` elsewhere. A freshly
prepared ancilla block carries no error from the past; its preparation noise enters as faults of
the next round. -/
def resetSetMat [DecidableEq β] (I : Finset β) : Matrix β β F2 :=
  diagonal fun i => if i ∈ I then 0 else 1

/-- A reset clears the error on the reset blocks and keeps it elsewhere. -/
theorem blin_resetSetMat [Fintype β] [DecidableEq β] (I : Finset β) (u : β × Q → F2) (i : β)
    (q : Q) : blin (resetSetMat I) u (i, q) = if i ∈ I then 0 else u (i, q) := by
  simp only [blin, resetSetMat]
  rw [sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ (Ne.symm hj), zero_mul])
    (by simp), diagonal_apply_eq]
  split_ifs <;> simp

/-- Resetting one block is `resetMat`. -/
theorem resetSetMat_singleton [DecidableEq β] (i : β) : resetSetMat {i} = resetMat i := by
  ext j k
  by_cases h : j = k
  · subst h
    by_cases hj : j = i <;> simp [resetSetMat, resetMat, hj]
  · simp [resetSetMat, resetMat, h]

/-- A reset is symmetric: it acts in the same way on `Z` errors. -/
theorem resetSetMat_transpose [DecidableEq β] (I : Finset β) :
    (resetSetMat I)ᵀ = resetSetMat I := by
  rw [resetSetMat, diagonal_transpose]

/-- A reset has at most one nonzero entry per row. -/
theorem resetSetMat_row_le [Fintype β] [DecidableEq β] (I : Finset β) (i : β) :
    #(univ.filter fun j => resetSetMat I i j ≠ 0) ≤ 1 := by
  refine (card_le_card (t := {i}) fun j hj => ?_).trans (card_singleton i).le
  rw [mem_filter] at hj
  rw [mem_singleton]
  by_contra h
  exact hj.2 (diagonal_apply_ne _ (Ne.symm h))

/-- A reset has at most one nonzero entry per column. -/
theorem resetSetMat_col_le [Fintype β] [DecidableEq β] (I : Finset β) (j : β) :
    #(univ.filter fun i => resetSetMat I i j ≠ 0) ≤ 1 := by
  refine (card_le_card (t := {j}) fun i hi => ?_).trans (card_singleton j).le
  rw [mem_filter] at hi
  rw [mem_singleton]
  by_contra h
  exact hi.2 (diagonal_apply_ne _ h)

/-! ### Layers of transversal CNOTs -/

/-- A set of (control, target) pairs is a layer of CNOTs if no pair has equal coordinates and two
different pairs share no block. -/
def IsCnotLayer (P : Finset (β × β)) : Prop :=
  (∀ e ∈ P, e.1 ≠ e.2) ∧
    ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2

/-- The layer of transversal CNOTs along the pairs `P`, acting on `X` errors: the error of each
control `c` is added to its target `t` (entry `(t, c)`). For a layer (`IsCnotLayer P`) it is an
involution (`cnotLayerMat_mul_self`), so these are gate steps for which the `Z` model `blin Mᵀ`
of the error-tracking theorems is exact. -/
def cnotLayerMat [DecidableEq β] (P : Finset (β × β)) : Matrix β β F2 :=
  fun i j => if i = j then 1 else if (j, i) ∈ P then 1 else 0

/-- In a layer every target has one control. -/
theorem IsCnotLayer.ctrl_unique {P : Finset (β × β)} (hP : IsCnotLayer P) {c c' t : β}
    (h : (c, t) ∈ P) (h' : (c', t) ∈ P) : c = c' := by
  by_contra hc
  exact (hP.2 _ h _ h' fun e => hc (congrArg Prod.fst e)).2.2.2 rfl

/-- In a layer every control has one target. -/
theorem IsCnotLayer.tgt_unique {P : Finset (β × β)} (hP : IsCnotLayer P) {c t t' : β}
    (h : (c, t) ∈ P) (h' : (c, t') ∈ P) : t = t' := by
  by_contra ht
  exact (hP.2 _ h _ h' fun e => ht (congrArg Prod.snd e)).1 rfl

/-- In a layer a control is not a target. -/
theorem IsCnotLayer.not_mem_of_ctrl {P : Finset (β × β)} (hP : IsCnotLayer P) {c t : β}
    (h : (c, t) ∈ P) (x : β) : (x, c) ∉ P := by
  intro h'
  by_cases e : (c, t) = (x, c)
  · exact hP.1 _ h (congrArg Prod.snd e).symm
  · exact (hP.2 _ h _ h' e).2.1 rfl

/-- Swapping controls and targets of a layer gives a layer. -/
theorem IsCnotLayer.swap {P : Finset (β × β)} [DecidableEq β] (hP : IsCnotLayer P) :
    IsCnotLayer (P.image Prod.swap) := by
  refine ⟨fun e he => ?_, fun e he e' he' hne => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    exact (hP.1 f hf).symm
  · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    obtain ⟨f', hf', rfl⟩ := mem_image.1 he'
    have h := hP.2 f hf f' hf' fun h => hne (h ▸ rfl)
    exact ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩

/-- One CNOT is a layer. -/
theorem isCnotLayer_singleton {c t : β} (h : c ≠ t) : IsCnotLayer ({(c, t)} : Finset (β × β)) :=
  ⟨by simpa using h, by simp⟩

/-- A single transversal CNOT is the layer of one pair. -/
theorem cnotLayerMat_singleton [DecidableEq β] (c t : β) : cnotLayerMat {(c, t)} = cnotMat c t := by
  ext i j
  simp [cnotMat, cnotLayerMat, and_comm]

/-- The `Z` sector of a CNOT layer is the layer with controls and targets swapped. -/
theorem cnotLayerMat_transpose [DecidableEq β] (P : Finset (β × β)) :
    (cnotLayerMat P)ᵀ = cnotLayerMat (P.image Prod.swap) := by
  ext i j
  have key : (j, i) ∈ P.image Prod.swap ↔ (i, j) ∈ P := by
    refine ⟨fun h => ?_, fun h => mem_image.2 ⟨(i, j), h, rfl⟩⟩
    obtain ⟨f, hf, e⟩ := mem_image.1 h
    rwa [show f = (i, j) by rw [← Prod.swap_swap f, e]; rfl] at hf
  by_cases hij : i = j
  · subst hij
    simp [cnotLayerMat]
  · simp [cnotLayerMat, hij, Ne.symm hij, key]

/-- A CNOT layer adds the error of the control to the target. -/
theorem blin_cnotLayerMat_target [Fintype β] [DecidableEq β] {P : Finset (β × β)}
    (hP : IsCnotLayer P)
    {c t : β} (h : (c, t) ∈ P) (u : β × Q → F2) (q : Q) :
    blin (cnotLayerMat P) u (t, q) = u (t, q) + u (c, q) := by
  rw [← blin_cnotMat_target (hP.1 _ h) u q]
  refine blin_congr_row (fun j => ?_) u q
  by_cases hj : t = j
  · simp [cnotLayerMat, cnotMat, hj]
  · have : (j, t) ∈ P ↔ j = c := ⟨fun h' => hP.ctrl_unique h' h, fun e => e ▸ h⟩
    simp [cnotLayerMat, cnotMat, hj, this]

/-- A CNOT layer keeps the error of every block that is not a target. -/
theorem blin_cnotLayerMat_ne [Fintype β] [DecidableEq β] {P : Finset (β × β)} {i : β}
    (hi : ∀ c, (c, i) ∉ P) (u : β × Q → F2) (q : Q) :
    blin (cnotLayerMat P) u (i, q) = u (i, q) := by
  simp only [blin]
  rw [sum_eq_single i (fun j _ hj => by simp [cnotLayerMat, Ne.symm hj, hi]) (by simp)]
  simp [cnotLayerMat]

/-- A CNOT layer has at most two nonzero entries per row. -/
theorem cnotLayerMat_row_le [Fintype β] [DecidableEq β] {P : Finset (β × β)} (hP : IsCnotLayer P)
    (i : β) : #(univ.filter fun j => cnotLayerMat P i j ≠ 0) ≤ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ j, (j, i) ∈ P → j = c := by
    by_cases h : ∃ c, (c, i) ∈ P
    · obtain ⟨c, hc⟩ := h
      exact ⟨c, fun j hj => hP.ctrl_unique hj hc⟩
    · exact ⟨i, fun j hj => (h ⟨j, hj⟩).elim⟩
  refine (card_le_card (t := {i, c}) fun j hj => ?_).trans card_le_two
  rw [mem_filter] at hj
  rw [mem_insert, mem_singleton]
  by_contra hcon
  push Not at hcon
  have hP' : (j, i) ∉ P := fun h => hcon.2 (hc j h)
  exact hj.2 (by simp [cnotLayerMat, Ne.symm hcon.1, hP'])

/-- A CNOT layer has at most two nonzero entries per column. -/
theorem cnotLayerMat_col_le [Fintype β] [DecidableEq β] {P : Finset (β × β)} (hP : IsCnotLayer P)
    (j : β) : #(univ.filter fun i => cnotLayerMat P i j ≠ 0) ≤ 2 := by
  have h := cnotLayerMat_row_le hP.swap j
  rw [← cnotLayerMat_transpose] at h
  exact h

/-- **A CNOT layer is an involution.** Write it as `1 + E` with `E` the control-to-target
entries; `E * E = 0` because no control is a target, and `E + E = 0` over `F2`. So the true
action `blin ((M⁻¹)ᵀ) = blin Mᵀ` on `Z` errors is the one used by the error-tracking theorems. -/
theorem cnotLayerMat_mul_self [Fintype β] [DecidableEq β] {P : Finset (β × β)}
    (hP : IsCnotLayer P) : cnotLayerMat P * cnotLayerMat P = 1 := by
  set E : Matrix β β F2 := fun i j => if (j, i) ∈ P then 1 else 0 with hE
  have h1 : cnotLayerMat P = 1 + E := by
    ext i j
    rw [Matrix.add_apply, hE]
    by_cases hij : i = j
    · subst hij
      have : (i, i) ∉ P := fun h => hP.1 _ h rfl
      simp [cnotLayerMat, this]
    · simp [cnotLayerMat, hij, one_apply_ne hij]
  have h2 : E * E = 0 := by
    ext i k
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun j _ => ?_
    by_cases hji : (j, i) ∈ P
    · simp [hE, hP.not_mem_of_ctrl hji k]
    · simp [hE, hji]
  have h3 : E + E = 0 := by
    ext i j
    rw [Matrix.add_apply, Matrix.zero_apply]
    generalize E i j = x
    fin_cases x <;> rfl
  rw [h1, add_mul, mul_add, mul_add, h2, add_zero]
  simp only [one_mul, mul_one]
  rw [add_assoc, h3, add_zero]

/-! ### Teleportation steps -/

/-- The teleportation step from block `x` into the fresh block `y`: a transversal CNOT `x → y`,
after which the measured block `x` is reset for reuse. This merged step is not an involution, so
the `Z` model `blin Mᵀ` of the error-tracking theorems is not exact for it; the corollary
`SingleShotCSS.exists_css_polylog_blocks_teleport` is to be applied to the step sequence
`cnotMat x y` (a layer, `cnotLayerMat_singleton`), then `resetSetMat {x}`. -/
def teleMat [Fintype β] [DecidableEq β] (x y : β) : Matrix β β F2 :=
  resetSetMat {x} * cnotMat x y

/-- The action of a teleportation step on `X` errors. -/
theorem blin_teleMat [Fintype β] [DecidableEq β] (x y : β) (u : β × Q → F2) (i : β) (q : Q) :
    blin (teleMat x y) u (i, q) = if i = x then 0 else blin (cnotMat x y) u (i, q) := by
  rw [teleMat, blin_mul, blin_resetSetMat]
  simp only [mem_singleton]

/-- After a teleportation step the error of the source block is cleared. -/
theorem blin_teleMat_source [Fintype β] [DecidableEq β] (x y : β) (u : β × Q → F2) (q : Q) :
    blin (teleMat x y) u (x, q) = 0 := by
  simp [blin_teleMat]

/-- A teleportation step adds the error of the source block to the target block. -/
theorem blin_teleMat_target [Fintype β] [DecidableEq β] {x y : β} (hxy : x ≠ y)
    (u : β × Q → F2) (q : Q) : blin (teleMat x y) u (y, q) = u (y, q) + u (x, q) := by
  rw [blin_teleMat]
  simp only [Ne.symm hxy, ↓reduceIte]
  exact blin_cnotMat_target hxy u q

/-- A teleportation step keeps the error of the other blocks. -/
theorem blin_teleMat_ne [Fintype β] [DecidableEq β] {x y i : β} (hx : i ≠ x) (hy : i ≠ y)
    (u : β × Q → F2) (q : Q) : blin (teleMat x y) u (i, q) = u (i, q) := by
  rw [blin_teleMat]
  simp only [hx, ↓reduceIte]
  exact blin_cnotMat_ne hy u q

/-- The `Z` sector of a teleportation step: the reset, then the reversed CNOT. -/
theorem teleMat_transpose [Fintype β] [DecidableEq β] (x y : β) :
    (teleMat x y)ᵀ = cnotMat y x * resetSetMat {x} := by
  rw [teleMat, transpose_mul, resetSetMat_transpose, SingleShotBlocks.cnotMat_transpose]

/-- A teleportation step has at most two nonzero entries per row. -/
theorem teleMat_row_le [Fintype β] [DecidableEq β] (x y i : β) :
    #(univ.filter fun j => teleMat x y i j ≠ 0) ≤ 2 :=
  (card_row_mul_le (resetSetMat_row_le {x}) (cnotMat_row_le x y) i).trans (by norm_num)

/-- A teleportation step has at most two nonzero entries per column. -/
theorem teleMat_col_le [Fintype β] [DecidableEq β] (x y j : β) :
    #(univ.filter fun i => teleMat x y i j ≠ 0) ≤ 2 :=
  (card_col_mul_le (resetSetMat_col_le {x}) (cnotMat_col_le x y) j).trans (by norm_num)

/-- The gate steps of gate teleportation: a layer of transversal CNOTs or a reset of some
blocks. A teleportation `x → y` is the two steps `cnotLayerMat {(x, y)}` and `resetSetMat {x}`.
For both kinds of step the `Z` model `blin Mᵀ` is exact. -/
def TeleStep [DecidableEq β] (M : Matrix β β F2) : Prop :=
  (∃ P, IsCnotLayer P ∧ M = cnotLayerMat P) ∨ ∃ I, M = resetSetMat I

/-- A transversal CNOT between two different blocks is a gate step. -/
theorem teleStep_cnotMat [DecidableEq β] {c t : β} (h : c ≠ t) : TeleStep (cnotMat c t) :=
  Or.inl ⟨{(c, t)}, isCnotLayer_singleton h, (cnotLayerMat_singleton c t).symm⟩

/-- A reset is a gate step. -/
theorem teleStep_resetSetMat [DecidableEq β] (I : Finset β) : TeleStep (resetSetMat I) :=
  Or.inr ⟨I, rfl⟩

/-- A teleportation gate step has at most two nonzero entries per row. -/
theorem TeleStep.row_le [Fintype β] [DecidableEq β] {M : Matrix β β F2} (h : TeleStep M)
    (i : β) : #(univ.filter fun j => M i j ≠ 0) ≤ 2 := by
  rcases h with ⟨P, hP, rfl⟩ | ⟨I, rfl⟩
  · exact cnotLayerMat_row_le hP i
  · exact (resetSetMat_row_le I i).trans (by norm_num)

/-- A teleportation gate step has at most two nonzero entries per column. -/
theorem TeleStep.col_le [Fintype β] [DecidableEq β] {M : Matrix β β F2} (h : TeleStep M)
    (j : β) : #(univ.filter fun i => M i j ≠ 0) ≤ 2 := by
  rcases h with ⟨P, hP, rfl⟩ | ⟨I, rfl⟩
  · exact cnotLayerMat_col_le hP j
  · exact (resetSetMat_col_le I j).trans (by norm_num)

end SingleShotBlocks

namespace SingleShotCSS

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Every teleportation circuit on `B` blocks of `hgp H H` fails with probability at most
`ε`.** This is `GatesMeasBound` with the degree hypotheses on the gates replaced by: every gate
step `Ms s` is a layer of transversal CNOTs or a reset of some blocks (`TeleStep`); a
teleportation is two such steps. For these steps the `Z` model `blin (Ms s)ᵀ` is exact. The code
is `hgp H H` for any `H : Matrix κ ι F2`. -/
def TeleMeasBound {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (H : Matrix κ ι F2) (S T B s K' : ℕ) (p ε : ℝ) : Prop :=
  ∀ (Ms : ℕ → Matrix (Fin B) (Fin B) F2), (∀ s, TeleStep (Ms s)) →
  ∀ (Meas : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T)),
    (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (w : Finset (Λ ⊕ RLoc (Fin B) (Qb κ ι) T) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (ad : Finset (Λ ⊕ RLoc (Fin B) (Qb κ ι) T) →
      ((ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T → F2) ×
        (RLoc (Fin B) (Qb κ ι) T → F2)) ×
      ((ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T → F2) ×
        (RLoc (Fin B) (Qb κ ι) T → F2)) → ℝ),
    (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
    ∑ ω, ∑ x, (if (CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s))
            (bstab (stab H)) decS (restrictTo (ω.toLeft.biUnion effX) x.1.1) ∨
          ∃ m ∈ Meas, CircNoisyMeasError (hgpHX H H) τX (fun s => blin (Ms s)) (stab H) decS
            decS₁ m (restrictTo (ω.toLeft.biUnion effX) x.1.1) (readFlip ω x.1.2)) ∨
        (CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
            (decR (Equiv.prodCongr (Equiv.refl (Fin B)) (Equiv.prodComm _ _))
              (Equiv.prodCongr (Equiv.refl (Fin B)) (hgpSwapEquiv _ _ _ _)) decS)
            (restrictTo (ω.toLeft.biUnion effZ) x.2.1) ∨
          ∃ m ∈ Meas, CircNoisyMeasError (hgpHZ H H) τZ (fun s => blin (Ms s)ᵀ) (stabZ H)
            (decR (Equiv.prodCongr (Equiv.refl (Fin B)) (Equiv.prodComm _ _))
              (Equiv.prodCongr (Equiv.refl (Fin B)) (hgpSwapEquiv _ _ _ _)) decS)
            (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m
            (restrictTo (ω.toLeft.biUnion effZ) x.2.1) (readFlip ω x.2.2))
        then w ω * ad ω x else 0) ≤ ε

/-- A failure bound for all circuits with gates of row and column degree `2` covers all
teleportation circuits. -/
theorem GatesMeasBound.teleMeasBound {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2}
    {S T B s K' : ℕ} {p ε : ℝ} (h : GatesMeasBound H S T B 2 2 s K' p ε) :
    TeleMeasBound H S T B s K' p ε :=
  fun Ms hMs => h Ms (fun s => (hMs s).row_le) (fun s => (hMs s).col_le)

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Gottesman's block architecture runs teleportation circuits, for any family.** Let `F` be a
`SingleShotCSSFamily` with degree bound `D`, rate `R` and overhead constant `Ω`. Fix a schedule
depth `S`, a composite-fault structure `(s, K')`, a rate `0 ≤ p ≤ p_comp(D, 2, 2, S, s, K')` and
a polynomial `A V^β`, and let `η > 0`. Then there are constants `K₀, c₀, e₀`, which do not depend
on the target `ε`, such that for every `ε > 0` and every scale `V` of a count `W`
(`Scale c₀ e₀ ε V W`: `W ≤ V`, `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ W` and `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ ε V`)
the `W` logical qubits fit in `B` blocks of some member `hgp (H m) (H m)`,
`W ≤ B k_m`, with at most `(1 + η) / R · W` data qubits, at most `(1 + η) Ω W` qubits in all and
at most `K₀ (⌊log₂ V⌋ + 1)²` data qubits per block, and for every number `T ≤ A V^β` of rounds
every circuit whose gate steps are CNOT layers and resets, with noisy transversal measurements,
fails with probability at most `ε` (`TeleMeasBound`) (Gottesman, arXiv:1310.2984, Sections 5–6;
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). The count `W` measures the logical
qubits and the space, the scale `V` the block size and the rounds; as in the source, the block
size does not depend on `ε` (arXiv:1310.2984, Section 7, lines 597–602 and eq. (choosei)). -/
theorem polylog_blocks_teleport (F : SingleShotCSSFamily κ ι D R) (S s K' : ℕ) {p A β η : ℝ}
    (hs1 : 1 ≤ s) (hK1 : 1 ≤ K') (hp0 : 0 ≤ p) (hp : p ≤ pcompGate D 2 2 S s K') (hA : 0 ≤ A)
    (hη : 0 < η) :
    ∃ K₀ c₀ e₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W → ∃ m B : ℕ,
      W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
      ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ (1 + η) / R * W ∧
      ((B * (Fintype.card (Qb (κ m) (ι m)) + Fintype.card (κ m × ι m) +
          Fintype.card (ι m × κ m)) : ℕ) : ℝ) ≤ (1 + η) * F.overhead * W ∧
      Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
      ∀ T : ℕ, (T : ℝ) ≤ A * (V : ℝ) ^ β → TeleMeasBound (F.H m) S T B s K' p ε := by
  obtain ⟨K₀, c₀, e₀, hK₀⟩ := F.polylog_blocks_gates_meas (β := β) S s K' 2 2 hs1 hK1
    (by norm_num) (by norm_num) hp0 hp hp hA hη
  exact ⟨K₀, c₀, e₀, fun ε hε V W hVW => (hK₀ ε hε V W hVW).imp fun m => Exists.imp fun B h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun T hT => (h.2.2.2.2 T hT).teleMeasBound⟩⟩

end SingleShotCSSFamily

namespace SingleShotCSS

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Gottesman's block architecture runs teleportation circuits.** Let `121 ≤ c < r`. There are
Gallager codes `H m` whose hypergraph products have at least `k_m` logical qubits and both
distances greater than `A_m`, such that the following holds (the Gallager instance of
`SingleShotCSSFamily.polylog_blocks_teleport`). Fix a schedule depth `S`, a
composite-fault structure `(s, K')`, a rate `0 ≤ p ≤ p_comp(r, 2, 2, S, s, K')`, a polynomial
`A V^β`, and let `η > 0`. Then there are constants `K₀, c₀, e₀`, which do not depend on the
target `ε`, such that for every `ε > 0` and every scale `V` of a count `W` (`Scale c₀ e₀ ε V W`;
`W` the logical qubits, `V` the scale of the block size and the rounds, arXiv:1310.2984,
Section 7, lines 597–602 and eq. (choosei)) the `W` logical qubits fit in `B` blocks
of some `hgp (H m) (H m)`, `W ≤ B k_m`, with at
most `(1 + η) (r² + c²) / (r - c)² · W` data qubits in all and at most `K₀ (⌊log₂ V⌋ + 1)²` data
qubits per block, and for every number `T ≤ A V^β` of rounds every circuit whose gate steps are
CNOT layers and resets (a teleportation being a CNOT layer followed by a reset), with noisy
transversal measurements, fails with probability at most `ε` (`TeleMeasBound`). -/
theorem exists_css_polylog_blocks_teleport {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(cn (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      ∀ (S s K' : ℕ) {p A β η : ℝ}, 1 ≤ s → 1 ≤ K' → 0 ≤ p → p ≤ pcompGate r 2 2 S s K' →
        0 ≤ A → 0 ≤ β → 0 < η →
      ∃ K₀ c₀ e₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W → ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical ∧
        ((B * famN c r m : ℕ) : ℝ) ≤ (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W ∧
        famN c r m ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (V : ℝ) ^ β → TeleMeasBound (H m) S T B s K' p ε := by
  obtain ⟨H, hdeg, hk, hd, hu⟩ := exists_gallager_ss hc121 hcr
  refine ⟨H, hdeg, hk, hd, fun S s K' p A β η hs hK hp0 hp hA _ hη => ?_⟩
  obtain ⟨K₀, c₀, e₀, hK₀⟩ := (gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2)
    hu).polylog_blocks_teleport (β := β) S s K' hs hK hp0 hp hA hη
  exact ⟨K₀, c₀, e₀, fun ε hε V W hVW => (hK₀ ε hε V W hVW).imp fun m => Exists.imp fun B h =>
    ⟨h.1, gallager_data_le h.2.1, gallager_block_le h.2.2.2.1, h.2.2.2.2⟩⟩
end SingleShotCSS
