/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program
import FTQCSkel.FT.Universal.LinSpan

/-!
# A parallel schedule of the program of a circuit with feed-forward

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (locations
in time steps, several locations per step on disjoint qubits, classical results controlling
later locations) and Theorem 10.4 (size `O(T polylog (T / ε))`).

`FProg.prog A J` lists the locations of the memory model of a circuit with feed-forward `A`:
one reset per qubit, then the translation `trOp` of every location of `A`. `ParBook` runs it
one location per step, which makes the filled circuit quadratic. Here the locations of `A` get
time steps `θ : A.C.L → ℕ`; the condition `OpSched` says that two locations sharing a step, or
listed against the order of their steps, act on disjoint qubits and do not read each other's
records. The program then runs at the steps `progTime A J θ`: the location of `A` at step `θ l`
at the steps `2 θ l + 2` (and `2 θ l + 3` for the measurement of its record qubit), the reset
of a qubit one step before its first location, the reset of a record qubit one step before its
location, the two final idle locations at the steps `1` and `2`. This is a valid schedule, and
the spans of its qubits are twice those of the circuit plus a constant per qubit and per
label, so the filled circuit has size linear in the number of locations plus the spans.

## Main definitions

* `FProg.PhIndep`, `FProg.OpSched`: a schedule of the labels of a list of locations.
* `FProg.labelsOn`, `FProg.opSpan`, `FProg.firstT`: the locations on a qubit, its span, its
  first step.
* `FProg.progTime`: the schedule of the program.

## Main statements

* `FProg.isSched_progTime`: the schedule of the program is valid.
* `FProg.sum_span_progTime_le`, `FProg.wtot_prog_le`, `FProg.wlen_prog_le`: the size of the
  filled program and the wait locations before one location.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower

section Generic

variable {L Q : Type}

/-- **The flag of `l` does not read the record of `z`**: the phase flag `ph κ l` is unchanged
when the record `κ` changes at `z` only. -/
def PhIndep (ph : (L → Bool) → L → Bool) (z l : L) : Prop :=
  ∀ κ κ' : L → Bool, (∀ w, w ≠ z → κ w = κ' w) → ph κ l = ph κ' l

/-- **A schedule of the labels of a list of locations** (Definition 10.1): two locations of the
list whose steps are not in the order of the list act on disjoint qubits, and neither flag
reads the record of the other. -/
def OpSched (ph : (L → Bool) → L → Bool) (θ : L → ℕ) (P : List (L × Op Q)) : Prop :=
  P.Pairwise fun x y => θ y.1 ≤ θ x.1 →
    x.2.supp.Disjoint y.2.supp ∧ PhIndep ph x.1 y.1 ∧ PhIndep ph y.1 x.1

/-- **Steps increasing along the list** are a schedule. -/
theorem opSched_of_lt (ph : (L → Bool) → L → Bool) {θ : L → ℕ} {P : List (L × Op Q)}
    (h : P.Pairwise fun x y => θ x.1 < θ y.1) : OpSched ph θ P :=
  h.imp fun hxy hyx => absurd hxy (not_lt.mpr hyx)

variable [DecidableEq L] [DecidableEq Q]

/-- **The labels of the locations on the qubit `q`.** -/
def labelsOn (P : List (L × Op Q)) (q : Q) : Finset L :=
  ((P.filter fun x => decide (q ∈ x.2.supp)).map Prod.fst).toFinset

/-- **The span of the qubit `q`**: the largest number of steps from one location on `q` to
another; `0` without two locations on `q`. -/
def opSpan (θ : L → ℕ) (P : List (L × Op Q)) (q : Q) : ℕ :=
  (labelsOn P q ×ˢ labelsOn P q).sup fun p => θ p.2 - θ p.1

/-- **The first step of the qubit `q`**: the least step of a location on `q`; `0` without a
location on `q`. -/
def firstT (θ : L → ℕ) (P : List (L × Op Q)) (q : Q) : ℕ :=
  ((P.filter fun x => decide (q ∈ x.2.supp)).map fun x => θ x.1).min?.getD 0

/-- Two locations on `q` are at most the span of `q` apart. -/
theorem sub_le_opSpan (θ : L → ℕ) {P : List (L × Op Q)} {q : Q} {x y : L × Op Q} (hx : x ∈ P)
    (hy : y ∈ P) (hqx : q ∈ x.2.supp) (hqy : q ∈ y.2.supp) : θ y.1 - θ x.1 ≤ opSpan θ P q := by
  have hm : ∀ z ∈ P, q ∈ z.2.supp → z.1 ∈ labelsOn P q := fun z hz hq =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, by simpa using hq⟩,
      rfl⟩)
  have h : (x.1, y.1) ∈ labelsOn P q ×ˢ labelsOn P q :=
    Finset.mem_product.mpr ⟨hm x hx hqx, hm y hy hqy⟩
  exact Finset.le_sup (f := fun p : L × L => θ p.2 - θ p.1) h

end Generic

section Prog

variable {Out : Type} (A : FCircuit Out)

/-- **The steps of the locations of `trOp A x`**: `2 θ l + 2`, and `2 θ l + 3` for the
measurement of the record qubit. -/
def trTs (θ : A.C.L → ℕ) (x : A.C.L × Op A.C.Q) : List ℕ :=
  match x.2 with
  | .meas _ => [2 * θ x.1 + 2, 2 * θ x.1 + 3]
  | _ => [2 * θ x.1 + 2]

/-- **The step of the reset of a qubit of the program**: one step before the first location on
a qubit of the circuit, one step before its location on a record qubit, the step `0` on the
spare qubit. -/
def resetT (θ : A.C.L → ℕ) : UQ A → ℕ
  | .inl q => 2 * firstT θ A.C.prog q + 1
  | .inr (some l) => 2 * θ l + 1
  | .inr none => 0

/-- **The steps of the locations of the program**, in the order of `progKs A J`. -/
noncomputable def progTs (θ : A.C.L → ℕ) : List ℕ :=
  (Finset.univ : Finset (UQ A)).toList.map (resetT A θ) ++ A.C.prog.flatMap (trTs A θ)

/-- **The schedule of the program of a circuit with feed-forward**: the steps `progTs`, and
the steps `1` and `2` for the two final idle locations on the spare qubit. -/
noncomputable def progTime (J : Finset A.C.Q) (θ : A.C.L → ℕ)
    (j : Fin ((progKs A J).length + 2)) : ℕ :=
  (progTs A θ).getD j.val (j.val - (progKs A J).length + 1)

/-- The steps of the translation of a location are as many as its locations. -/
theorem length_trTs (θ : A.C.L → ℕ) (x : A.C.L × Op A.C.Q) :
    (trTs A θ x).length = (trOp A x).length := by
  obtain ⟨l, op⟩ := x
  cases op <;> simp [trTs, trOp, apply_ite List.length]

/-- The steps of the program are as many as its locations. -/
theorem length_progTs (J : Finset A.C.Q) (θ : A.C.L → ℕ) :
    (progTs A θ).length = (progKs A J).length := by
  simp only [progTs, progKs, bodyKs, resetKs, List.length_append, List.length_map,
    List.length_flatMap, length_trTs]

-- SKEL unit=g10.lin_prog size=L route=positions: j < card UQ is the reset of the j-th element of
--   univ.toList (resetK), then the body in blocks trOp x (List.getElem_append, flatMap); the two
--   last are idle on inr none at steps 1, 2. Pairs (i < j, τ j ≤ τ i): reset/reset distinct
--   qubits (nodup_toList); reset of inl q (step 2 firstT + 1) vs body: a body location on inl q
--   has step ≥ 2 θ + 2 > (firstT ≤ θ); reset of inr (some l) vs body: only trOp of label l
--   touches it, at 2 θ l + 2, + 3; resets read nothing and write nothing; body/body of labels
--   x before y: τ j ≤ τ i forces θ y ≤ θ x, then hθ gives disjoint supports (record qubits
--   differ by A.C.nodup) and PhIndep both ways, which is ReadsOn for the phase location (it
--   reads the memory through recOf) against the write {inr (some x.1)} of measZ; same label:
--   steps increase. Final idles: blk {inr none}, steps 1, 2, everything else on inr none is
--   its reset at step 0; QK.readsOn_idle, QK.readsOn_of_forall_mem (wr idle = ∅)
/-- **The schedule of the program is valid** (Definition 10.1) when the steps of the circuit
are a schedule. -/
theorem isSched_progTime (J : Finset A.C.Q) {θ : A.C.L → ℕ} (hθ : OpSched A.ph θ A.C.prog) :
    (prog A J).IsSched (progTime A J θ) := by
  sorry

-- SKEL unit=g10.lin_prog size=M route=locations on inl q: its reset at 2 firstT + 1 and, for
--   each x ∈ A.C.prog with q ∈ x.2.supp, one location at 2 θ x.1 + 2 (the cx of a measurement
--   included, its measZ is on the record qubit); firstT is θ of some such x (List.min?_mem)
--   and ≤ θ of every such x (List.min?_le); pairwise differences ≤ 2 opSpan + 1 via
--   sub_le_opSpan; without such x only the reset: span 0
/-- **The span of a qubit of the circuit** in the program is at most twice its span in the
circuit, plus two. -/
theorem span_inl_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) (q : A.C.Q) :
    (prog A J).span (progTime A J θ) (.inl q) ≤ 2 * opSpan θ A.C.prog q + 2 := by
  sorry

-- SKEL unit=g10.lin_prog size=S route=the locations on inr (some l): its reset at 2 θ l + 1
--   and, if l labels a measurement, the cx at 2 θ l + 2 and the measZ at 2 θ l + 3 (labels are
--   distinct: A.C.nodup)
/-- **The span of a record qubit** is at most `2`. -/
theorem span_rec_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) (l : A.C.L) :
    (prog A J).span (progTime A J θ) (.inr (some l)) ≤ 2 := by
  sorry

-- SKEL unit=g10.lin_prog size=S route=the locations on inr none: its reset at step 0 and the
--   two final idle locations at steps 1 and 2; no location of the body acts on it
/-- **The span of the spare qubit** is at most `2`. -/
theorem span_spare_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) :
    (prog A J).span (progTime A J θ) (.inr none) ≤ 2 := by
  sorry

/-- **The spans of the program**: twice the spans of the circuit, plus two per qubit, two per
label and two. -/
theorem sum_span_progTime_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) :
    ∑ q, (prog A J).span (progTime A J θ) q ≤
      ∑ q : A.C.Q, (2 * opSpan θ A.C.prog q + 2) + 2 * Fintype.card A.C.L + 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  have h1 := Finset.sum_le_sum fun q (_ : q ∈ (univ : Finset A.C.Q)) => span_inl_le A J θ q
  have h2 := Finset.sum_le_sum fun l (_ : l ∈ (univ : Finset A.C.L)) => span_rec_le A J θ l
  have h3 := span_spare_le A J θ
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

/-- **The size of the filled program** under a schedule of the circuit. -/
theorem wtot_prog_le (J : Finset A.C.Q) {θ : A.C.L → ℕ} (hθ : OpSched A.ph θ A.C.prog) :
    (prog A J).wtot (progTime A J θ) ≤ (progKs A J).length + 2 +
      (∑ q : A.C.Q, (2 * opSpan θ A.C.prog q + 2) + 2 * Fintype.card A.C.L + 2) :=
  (QSpec.wtot_le_span (isSched_progTime A J hθ)).trans
    (Nat.add_le_add_left (sum_span_progTime_le A J θ) _)

/-- **The wait locations before one location of the program**, uniformly. -/
theorem wlen_prog_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) (j : Fin ((progKs A J).length + 2)) :
    (prog A J).wlen (progTime A J θ) j ≤
      1 + (∑ q : A.C.Q, (2 * opSpan θ A.C.prog q + 2) + 2 * Fintype.card A.C.L + 2) :=
  ((prog A J).wlen_le_sum_span _ j).trans (Nat.add_le_add_left (sum_span_progTime_le A J θ) 1)

end Prog

end FProg

end MemTower

end HilbertMB
