/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BipartiteEdgeColoring
import FTQCLean.FT.ConstantOverheadCSS
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Proper schedules of syndrome-extraction circuits

The extraction circuits of `FTQCLean.FT.ConstantOverheadCircuit` and
`FTQCLean.FT.ConstantOverheadCSS` place the two-qubit gate between check `j` and qubit `q` at the
time step `τ j q` of a clock of `S` steps. Their noise bounds hold for an arbitrary schedule `τ`,
and the depth `S` enters only through the constants. For the noiseless circuit to measure the
checks, the schedule must be **proper**: the gates of one check are at distinct steps (one ancilla
takes part in one gate per step), and the gates on one qubit are at distinct steps (one data
qubit takes part in one gate per step).

A proper schedule is a proper edge colouring of the bipartite check–qubit graph, whose edges are
the nonzero entries of the check matrix. By König's theorem
(`BipartiteEdgeColoring.exists_proper_of_degree_le`), a check matrix with rows and columns of
weight at most `S` has a proper schedule of depth `S` (`ExtractionSchedule.exists_isProper`).

For a CSS code on a common clock (`ConstantOverheadCSS`), the gates of both types of checks on a
data qubit must be at distinct steps. So the schedule is a proper schedule of the stacked check
matrix, and the depth is bounded by the row weights and by the sums of the column weights of the
two types (`ExtractionSchedule.exists_isProper_css`).

## Main results

* `ExtractionSchedule.IsProper`, `ExtractionSchedule.exists_isProper`.
* `ExtractionSchedule.IsProperCSS`, `ExtractionSchedule.exists_isProper_css`.
* `ConstantOverheadCSS.CSSLDPCFamily.exists_isProperCSS`: every block of a CSS LDPC family
  (checks of weight at most `r`, qubits in at most `c` checks of each type) has a proper
  common-clock schedule of any depth `S ≥ max r (2 c)`, `S > 0`.
-/

open Finset Matrix

namespace ExtractionSchedule

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]

/-- **A proper schedule** for the checks `H`: the gates of a check are at distinct time steps,
and the gates on a qubit are at distinct time steps. -/
def IsProper (H : Matrix C Q F2) {S : ℕ} (τ : C → Q → Fin S) : Prop :=
  (∀ j q q', H j q ≠ 0 → H j q' ≠ 0 → τ j q = τ j q' → q = q') ∧
    ∀ q j j', H j q ≠ 0 → H j' q ≠ 0 → τ j q = τ j' q → j = j'

omit [DecidableEq Q] in
/-- The degree of a check in the check–qubit graph is the weight of its row. -/
theorem degL_eq (H : Matrix C Q F2) (j : C) :
    BipartiteEdgeColoring.degL (univ.filter fun x : C × Q => H x.1 x.2 ≠ 0) j =
      hammingNorm (H.row j) := by
  classical
  unfold BipartiteEdgeColoring.degL hammingNorm
  refine card_bij (fun x _ => x.2) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun q hq => ?_)
  · obtain ⟨hxP, hj⟩ := mem_filter.1 hx
    subst hj
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hxP).2⟩
  · exact Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) h
  · refine ⟨(j, q), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩, rfl⟩
    simpa [Matrix.row] using (mem_filter.1 hq).2

omit [DecidableEq C] in
/-- The degree of a qubit in the check–qubit graph is the weight of its column. -/
theorem degR_eq (H : Matrix C Q F2) (q : Q) :
    BipartiteEdgeColoring.degR (univ.filter fun x : C × Q => H x.1 x.2 ≠ 0) q =
      hammingNorm (H.col q) := by
  classical
  unfold BipartiteEdgeColoring.degR hammingNorm
  refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun j hj => ?_)
  · obtain ⟨hxP, hj⟩ := mem_filter.1 hx
    subst hj
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hxP).2⟩
  · exact Prod.ext h ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  · refine ⟨(j, q), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩, rfl⟩
    simpa [Matrix.col] using (mem_filter.1 hj).2

omit [DecidableEq Q] [DecidableEq C] in
/-- **Proper schedules exist (König).** If every check has weight at most `S` and every qubit is
in at most `S` checks, with `S > 0`, there is a proper schedule of depth `S`. -/
theorem exists_isProper (H : Matrix C Q F2) {S : ℕ} (hS : 0 < S)
    (hrow : ∀ j, hammingNorm (H.row j) ≤ S) (hcol : ∀ q, hammingNorm (H.col q) ≤ S) :
    ∃ τ : C → Q → Fin S, IsProper H τ := by
  classical
  set P : Finset (C × Q) := univ.filter fun x => H x.1 x.2 ≠ 0 with hP
  obtain ⟨col, hlt, hprop⟩ := BipartiteEdgeColoring.exists_proper_of_degree_le P
    (fun j => (degL_eq H j).trans_le (hrow j)) (fun q => (degR_eq H q).trans_le (hcol q))
  have hmem : ∀ j q, H j q ≠ 0 → (j, q) ∈ P := fun j q h => mem_filter.2 ⟨mem_univ _, h⟩
  refine ⟨fun j q => if h : (j, q) ∈ P then ⟨col (j, q), hlt _ h⟩ else ⟨0, hS⟩,
    fun j q q' hq hq' h => ?_, fun q j j' hj hj' h => ?_⟩
  · simp only [hmem j q hq, hmem j q' hq', ↓reduceDIte, Fin.mk.injEq] at h
    by_contra hne
    exact hprop _ (hmem j q hq) _ (hmem j q' hq') (fun h' => hne (Prod.ext_iff.1 h').2)
      (Or.inl rfl) h
  · simp only [hmem j q hj, hmem j' q hj', ↓reduceDIte, Fin.mk.injEq] at h
    by_contra hne
    exact hprop _ (hmem j q hj) _ (hmem j' q hj') (fun h' => hne (Prod.ext_iff.1 h').1)
      (Or.inr rfl) h

/-! ### Two types of checks on a common clock -/

variable {CX CZ : Type*} [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ]

/-- **A proper common-clock schedule** for the `X`-type checks `HX` and the `Z`-type checks `HZ`
on the same qubits: each schedule is proper, and on every qubit the gates of the two types are at
distinct time steps. -/
def IsProperCSS (HX : Matrix CX Q F2) (HZ : Matrix CZ Q F2) {S : ℕ} (τX : CX → Q → Fin S)
    (τZ : CZ → Q → Fin S) : Prop :=
  IsProper HX τX ∧ IsProper HZ τZ ∧ ∀ q jx jz, HX jx q ≠ 0 → HZ jz q ≠ 0 → τX jx q ≠ τZ jz q

omit [Fintype Q] [DecidableEq Q] [DecidableEq CX] [DecidableEq CZ] in
/-- The column of the stacked check matrix has the weight of the two columns together. -/
theorem hammingNorm_col_fromRows (HX : Matrix CX Q F2) (HZ : Matrix CZ Q F2) (q : Q) :
    hammingNorm ((Matrix.fromRows HX HZ).col q) =
      hammingNorm (HX.col q) + hammingNorm (HZ.col q) := by
  unfold hammingNorm
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  rfl

omit [DecidableEq Q] [DecidableEq CX] [DecidableEq CZ] in
/-- **Proper common-clock schedules exist.** If every check has weight at most `S` and every
qubit is in at most `S` checks of the two types together, with `S > 0`, there is a proper
common-clock schedule of depth `S`. -/
theorem exists_isProper_css (HX : Matrix CX Q F2) (HZ : Matrix CZ Q F2) {S : ℕ} (hS : 0 < S)
    (hrowX : ∀ j, hammingNorm (HX.row j) ≤ S) (hrowZ : ∀ j, hammingNorm (HZ.row j) ≤ S)
    (hcol : ∀ q, hammingNorm (HX.col q) + hammingNorm (HZ.col q) ≤ S) :
    ∃ (τX : CX → Q → Fin S) (τZ : CZ → Q → Fin S), IsProperCSS HX HZ τX τZ := by
  classical
  obtain ⟨τ, h1, h2⟩ := exists_isProper (Matrix.fromRows HX HZ) hS
    (fun j => by
      rcases j with j | j
      · exact hrowX j
      · exact hrowZ j)
    (fun q => (hammingNorm_col_fromRows HX HZ q).trans_le (hcol q))
  refine ⟨fun j q => τ (.inl j) q, fun j q => τ (.inr j) q, ⟨fun j q q' hq hq' h => ?_,
    fun q j j' hj hj' h => ?_⟩, ⟨fun j q q' hq hq' h => ?_, fun q j j' hj hj' h => ?_⟩,
    fun q jx jz hx hz h => ?_⟩
  · exact h1 (.inl j) q q' hq hq' h
  · exact Sum.inl_injective (h2 q (.inl j) (.inl j') hj hj' h)
  · exact h1 (.inr j) q q' hq hq' h
  · exact Sum.inr_injective (h2 q (.inr j) (.inr j') hj hj' h)
  · exact Sum.inl_ne_inr (h2 q (.inl jx) (.inr jz) hx hz h)

end ExtractionSchedule

namespace ConstantOverheadCSS.CSSLDPCFamily

open ExtractionSchedule

/-- **Every block of a CSS LDPC family has a proper common-clock schedule** of any depth
`S ≥ max r (2 c)` with `S > 0`. -/
theorem exists_isProperCSS (F : CSSLDPCFamily) (m : ℕ) {S : ℕ} (hS : 0 < S) (hr : F.r ≤ S)
    (hc : 2 * F.c ≤ S) :
    ∃ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S),
      IsProperCSS (F.Pp m).H (F.Pb m).H τp τb :=
  exists_isProper_css (F.Pp m).H (F.Pb m).H hS (fun j => (F.hrowp m j).trans hr)
    (fun j => (F.hrowb m j).trans hr)
    (fun q => (Nat.add_le_add (F.hcolp m q) (F.hcolb m q)).trans (by omega))

end ConstantOverheadCSS.CSSLDPCFamily
