/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.BipartiteEdgeColoring
import FTQCLean.FT.ConstantOverhead.Protocol.CSS
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Proper schedules of syndrome-extraction circuits

The extraction circuits of `FTQCLean.FT.ConstantOverhead.Protocol.Circuit` and
`FTQCLean.FT.ConstantOverhead.Protocol.CSS` place the two-qubit gate between check `j` and qubit `q`
at the time step `τ j q` of a clock of `S` steps. Their noise bounds hold for an arbitrary schedule
`τ`, and the depth `S` enters only through the constants. For the gates of a step to run in
parallel, the schedule must be **proper**: the gates of one check are at distinct steps (one ancilla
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

On a common clock a proper schedule is **not enough** for the noiseless circuit to measure the
checks (`ExtractionSchedule.exists_isProperCSS_not_isMeasuringCSS`). An `X`-type and a `Z`-type
check with common qubits must also be interleaved consistently: the number of common qubits on
which the `X`-type check comes first must be even, or else the two ancillas end up entangled and
both outcomes are random (`ExtractionSchedule.IsMeasuringCSS`). This holds when all gates of the
`X`-type checks precede those of the `Z`-type checks, which costs the sum of the two depths
(`ExtractionSchedule.exists_isMeasuringCSS`).
`FTQCLean.FT.ConstantOverhead.CircuitLaw.ExtractionCircuit` proves that a circuit with such a
schedule measures the checks.

## Main results

* `ExtractionSchedule.IsProper`, `ExtractionSchedule.exists_isProper`.
* `ExtractionSchedule.IsProperCSS`, `ExtractionSchedule.exists_isProper_css`.
* `ConstantOverheadCSS.CSSLDPCFamily.exists_isProperCSS`: every block of a CSS LDPC family
  (checks of weight at most `r`, qubits in at most `c` checks of each type) has a proper
  common-clock schedule of any depth `S ≥ max r (2 c)`, `S > 0`.
* `ExtractionSchedule.IsMeasuringCSS`, `ExtractionSchedule.exists_isMeasuringCSS`,
  `ConstantOverheadCSS.CSSLDPCFamily.exists_isMeasuringCSS`: the schedules for which the noiseless
  circuit measures the checks; every block of a CSS LDPC family has one of depth `2 S` for any
  `S ≥ max r c`, `S > 0`.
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

/-- **A common-clock schedule for which the noiseless circuit measures the checks**: it is proper,
and every `X`-type check comes before every `Z`-type check on an even number of their common
qubits. -/
structure IsMeasuringCSS (HX : Matrix CX Q F2) (HZ : Matrix CZ Q F2) {S : ℕ}
    (τX : CX → Q → Fin S) (τZ : CZ → Q → Fin S) : Prop where
  proper : IsProperCSS HX HZ τX τZ
  even_before : ∀ i j, Even #{q | HX i q ≠ 0 ∧ HZ j q ≠ 0 ∧ τX i q < τZ j q}

/-- **A proper common-clock schedule need not measure the checks**: for the checks `X X` and `Z Z`
on two qubits, let the `X`-type check come first on one qubit and second on the other. -/
theorem exists_isProperCSS_not_isMeasuringCSS :
    ∃ (HX HZ : Matrix (Fin 1) (Fin 2) F2) (τX τZ : Fin 1 → Fin 2 → Fin 2),
      HX * HZᵀ = 0 ∧ IsProperCSS HX HZ τX τZ ∧ ¬ IsMeasuringCSS HX HZ τX τZ := by
  have h1 : ∀ (j : Fin 1) (q q' : Fin 2), (![![0, 1]] : Fin 1 → Fin 2 → Fin 2) j q =
      (![![0, 1]] : Fin 1 → Fin 2 → Fin 2) j q' → q = q' := by decide
  have h2 : ∀ (j : Fin 1) (q q' : Fin 2), (![![1, 0]] : Fin 1 → Fin 2 → Fin 2) j q =
      (![![1, 0]] : Fin 1 → Fin 2 → Fin 2) j q' → q = q' := by decide
  refine ⟨!![1, 1], !![1, 1], ![![0, 1]], ![![1, 0]], by decide,
    ⟨⟨fun j q q' _ _ => h1 j q q', fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩,
      ⟨fun j q q' _ _ => h2 j q q', fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩,
      by decide⟩, fun h => ?_⟩
  exact absurd (h.even_before 0 0) (by decide)

omit [DecidableEq Q] [DecidableEq CX] [DecidableEq CZ] in
/-- **Measuring schedules exist.** If the checks commute, every check has weight at most `S` and
every qubit is in at most `S` checks of each type, with `S > 0`, then running first the `X`-type
and then the `Z`-type checks gives a measuring schedule of any depth `S' ≥ 2 S`. -/
theorem exists_isMeasuringCSS (HX : Matrix CX Q F2) (HZ : Matrix CZ Q F2) (hXZ : HX * HZᵀ = 0)
    {S S' : ℕ} (hS : 0 < S) (hS' : 2 * S ≤ S')
    (hrowX : ∀ j, hammingNorm (HX.row j) ≤ S) (hrowZ : ∀ j, hammingNorm (HZ.row j) ≤ S)
    (hcolX : ∀ q, hammingNorm (HX.col q) ≤ S) (hcolZ : ∀ q, hammingNorm (HZ.col q) ≤ S) :
    ∃ (τX : CX → Q → Fin S') (τZ : CZ → Q → Fin S'), IsMeasuringCSS HX HZ τX τZ := by
  classical
  obtain ⟨σX, hX1, hX2⟩ := exists_isProper HX hS hrowX hcolX
  obtain ⟨σZ, hZ1, hZ2⟩ := exists_isProper HZ hS hrowZ hcolZ
  have hlt : ∀ i j q q', (σX i q).val < S + (σZ j q').val := fun i j q q' => by omega
  refine ⟨fun i q => ⟨(σX i q).val, by omega⟩, fun j q => ⟨S + (σZ j q).val, by omega⟩,
    ⟨⟨fun i q q' h h' he => hX1 i q q' h h' (Fin.ext (Fin.mk.inj he)),
      fun q i i' h h' he => hX2 q i i' h h' (Fin.ext (Fin.mk.inj he))⟩,
     ⟨fun j q q' h h' he => hZ1 j q q' h h' (Fin.ext (Nat.add_left_cancel (Fin.mk.inj he))),
      fun q j j' h h' he => hZ2 q j j' h h' (Fin.ext (Nat.add_left_cancel (Fin.mk.inj he)))⟩,
     fun q i j _ _ he => (hlt i j q q).ne (Fin.mk.inj he)⟩, fun i j => ?_⟩
  have h0 : ∑ q, HX i q * HZ j q = 0 := congrFun (congrFun hXZ i) j
  have h2 : ∀ a b : F2, a * b = if a ≠ 0 ∧ b ≠ 0 then 1 else 0 := by decide
  simp only [h2] at h0
  rw [sum_boole] at h0
  simp only [Fin.mk_lt_mk, hlt, and_true]
  exact (ZMod.natCast_eq_zero_iff_even).1 h0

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

/-- **Measuring schedules for every block of a CSS LDPC family.** If the checks of the two types
commute, there is one of any depth `S' ≥ 2 S` with `S ≥ max r c`, `S > 0`. -/
theorem exists_isMeasuringCSS (F : CSSLDPCFamily) (m : ℕ)
    (hXZ : (F.Pp m).H * (F.Pb m).Hᵀ = 0) {S S' : ℕ} (hS : 0 < S) (hr : F.r ≤ S) (hc : F.c ≤ S)
    (hS' : 2 * S ≤ S') :
    ∃ (τp : F.Cp m → F.Q m → Fin S') (τb : F.Cb m → F.Q m → Fin S'),
      IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb :=
  ExtractionSchedule.exists_isMeasuringCSS _ _ hXZ hS hS' (fun j => (F.hrowp m j).trans hr)
    (fun j => (F.hrowb m j).trans hr) (fun q => (F.hcolp m q).trans hc)
    fun q => (F.hcolb m q).trans hc

end ConstantOverheadCSS.CSSLDPCFamily
