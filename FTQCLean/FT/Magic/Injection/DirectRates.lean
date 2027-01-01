/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Injection.CornerCircuit

/-!
# The faults of corner injection that no detector sees

In the injection experiment of `CornerCircuit.lean` the lines `directLinks b` connect the boundary
`X = 0` to a random check of the first round. A fault on such a line fires no detector and flips the
logical operator. This file computes the total rate of these faults **exactly**: for depolarizing
noise of rate `p` on every operation of the printed circuit it is `directCoeff b * p`, with
`directCoeff .Z = 34/5` and `directCoeff .X = 58/15` (`sum_directLinks_eq`).

The faults are errors of the preparation, of the waiting step and of the first `CNOT` gates of the
first two data qubits on the logical operator, and in the basis `Z` also of the ancillas of the two
checks next to them.
-/

open Finset Matrix QuantumCircuit

/-- **Rates through a map of labels**: the rate of `e` is the sum of the rates of the labels `w`
with `g w = e`; labels of rate zero may be left out. -/
theorem linkRate_bind_eq {Loc F E : Type*} [Fintype Loc] [DecidableEq F] [DecidableEq E]
    {f : Loc → Option F} {g : F → Option E} {q : Loc → ℝ} (hq : ∀ l, 0 ≤ q l) {e : E}
    (W : Finset F) (hW : ∀ w ∈ W, g w = some e)
    (h0 : ∀ w, g w = some e → w ∉ W → linkRate f q w = 0) :
    linkRate (fun l => (f l).bind g) q e = ∑ w ∈ W, linkRate f q w := by
  unfold linkRate at h0 ⊢
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  cases hl : f l with
  | none => simp
  | some w =>
    simp only [Option.bind_some, Option.some.injEq]
    rw [sum_ite_eq]
    by_cases hw : w ∈ W
    · rw [ite_eq_left hw, ite_eq_left (hW w hw)]
    · rw [ite_eq_right hw]
      split_ifs with hg
      · exact (sum_eq_zero_iff_of_nonneg fun l _ => hq l).1 (h0 w hg hw) l
          (mem_filter.2 ⟨mem_univ _, hl⟩)
      · rfl

namespace TimedCircuit

variable {ι : Type} [DecidableEq ι] [Fintype ι] {C : TimedCircuit ι} (φ : ℕ → ι → CheckBasis)

/-- **The exact rate of a wire** between the operation `op` of step `n` and the operation `op'` of
step `n + 1`. -/
theorem linkRate_wire_eq (p : ℕ → ℝ) {n : ℕ} (hn : n + 1 < C.N) {q : ι} {op op' : TimedOp ι}
    (hop : op ∈ C.ops n) (hq : q ∈ op.support) (hop' : op' ∈ C.ops (n + 1))
    (hq' : q ∈ op'.support) :
    linkRate (C.wire φ) (C.faultRate p) (n + 1, q) =
      p n * op.rateAfter (φ (n + 1)) q +
        p (n + 1) * op'.rateBefore (φ (n + 1)) (φ (n + 2)) q := by
  have huniq : ∀ k, ∀ o ∈ C.ops k, ∀ o' ∈ C.ops k, q ∈ o.support → o' ≠ o → q ∉ o'.support :=
    fun k o ho o' ho' h hne h' => disjoint_left.1 (C.disjoint k o ho o' ho' (Ne.symm hne)) h h'
  rw [linkRate_wire]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [sum_eq_single (⟨n, by omega⟩ : Fin C.N)]
    · rw [sum_eq_single op]
      · simp
      · intro o ho hne
        rw [TimedOp.rateAfter_eq_zero (huniq n op hop o ho hq hne)]
        simp
      · exact fun h => absurd hop h
    · intro k _ hk
      refine sum_eq_zero fun o _ => ?_
      rw [ite_eq_right fun h => hk (Fin.ext (by simpa using h.symm)), mul_zero]
    · simp
  · rw [sum_eq_single (⟨n + 1, hn⟩ : Fin C.N)]
    · rw [sum_eq_single op']
      · simp
      · intro o ho hne
        rw [TimedOp.rateBefore_eq_zero (huniq (n + 1) op' hop' o ho hq' hne)]
        simp
      · exact fun h => absurd hop' h
    · intro k _ hk
      refine sum_eq_zero fun o _ => ?_
      rw [ite_eq_right fun h => hk (Fin.ext h.symm), mul_zero]
    · simp

end TimedCircuit

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- The lines from the boundary `X = 0` to a random check of the first round. -/
def directLinks : CheckBasis → Finset (Sym2 (ℤ × ℤ × ℤ))
  | .Z => {s((0, 0, 0), (0, 1, 0)), s((0, 0, 1), (0, 1, 1)), s((1, 0, 1), (0, 1, 0)),
      s((1, 0, 2), (0, 1, 1))}
  | .X => {s((0, 0, 0), (0, 1, 0)), s((0, 0, 1), (0, 1, 1))}

/-- The total rate of the faults on the direct lines, in units of `p`. -/
noncomputable def directCoeff : CheckBasis → ℝ
  | .Z => 34 / 5
  | .X => 58 / 15

theorem linkRate_wire_zero {p : ℝ} (hp : 0 ≤ p) (q : Qubit m T) :
    linkRate ((circuit b m T).wire (frame b)) ((circuit b m T).faultRate (strength p p)) (0, q) =
      0 := by
  have h := wireRate_zero_le (b := b) hp hp (q.role b)
  rw [wireRate, Qubit.role_role] at h
  exact h.antisymm (linkRate_nonneg ((circuit b m T).faultRate_nonneg (strength_nonneg hp hp)) _)

theorem strength_self (p : ℝ) (n : ℕ) : strength p p n = p := by simp [strength]

/-- The rate of a wire of the printed circuit from the two operations at its ends. -/
theorem wire_eq (p : ℝ) {n : ℕ} (hn : n + 1 < 8 * T + 8) {q : Qubit m T}
    {op op' : TimedOp (Qubit m T)} (hop : HasOp b n op) (hq : q ∈ op.support)
    (hop' : HasOp b (n + 1) op') (hq' : q ∈ op'.support) :
    linkRate ((circuit b m T).wire (frame b)) ((circuit b m T).faultRate (strength p p))
        (n + 1, q) =
      p * op.rateAfter (frame b (n + 1)) q +
        p * op'.rateBefore (frame b (n + 1)) (frame b (n + 2)) q := by
  rw [TimedCircuit.linkRate_wire_eq (frame b) (strength p p) hn (mem_ops.2 hop) hq
    (mem_ops.2 hop') hq', strength_self, strength_self]

/-- Basis `Z`: the rate of the line `(0, 0, y)`, `(0, 1, y)`. -/
theorem linkRate_direct_Z {p : ℝ} (hp : 0 ≤ p) {y : ℕ} (hy : y < m) :
    linkRate (matchingGraph .Z m T).lab ((circuit .Z m T).faultRate (strength p p))
      s((0, 0, (y : ℤ)), (0, 1, (y : ℤ))) = 37 / 15 * p := by
  set d : Qubit m T := .h 0 ⟨y, by omega⟩ with hd
  set a : Qubit m T := .xa 0 0 ⟨y, hy⟩ with ha
  set z : Qubit m T := .za 0 ⟨0, by omega⟩ ⟨y, by omega⟩ with hz
  have hda : d ≠ a := by simp [hd, ha]
  have hdz : d ≠ z := by simp [hd, hz]
  refine (linkRate_bind_eq ((circuit .Z m T).faultRate_nonneg (strength_nonneg hp hp))
    ({(1, d), (2, d), (3, d), (3, a)} : Finset (ℕ × Qubit m T)) ?_ ?_).trans ?_
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp [link, Qubit.role, lag, hd, ha]
  · rintro ⟨n, q⟩ hw hn
    rcases n.eq_zero_or_pos with rfl | hn0
    · exact linkRate_wire_zero hp q
    refine absurd ?_ hn
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    cases q <;> simp only [Qubit.role, link_h_eq_some, link_v_eq_some, link_za_eq_some,
      link_xa_Z_eq_some, lag, Sym2.eq_iff, Prod.mk.injEq] at hw <;>
      simp only [hd, ha, reduceCtorEq, and_false, or_false, false_or, Qubit.h.injEq,
        Qubit.xa.injEq, Fin.ext_iff, Fin.val_zero] <;> omega
  · rw [sum_insert (by simp [hda]), sum_insert (by simp [hda]), sum_insert (by simp [hda]),
      sum_singleton,
      wire_eq p (n := 0) (op := .prep .Z d) (op' := .idle d) (by omega) (by simp [HasOp, hd])
        (by simp [TimedOp.support]) (by simp [HasOp, Waits, hd]) (by simp [TimedOp.support]),
      wire_eq p (n := 1) (op := .idle d) (op' := .cnot a d) (by omega) (by simp [HasOp, Waits, hd])
        (by simp [TimedOp.support]) (by simp [HasOp, HasCNOT, hd, ha]) (by simp [TimedOp.support]),
      wire_eq p (n := 2) (op := .cnot a d) (op' := .cnot d z) (by omega)
        (by simp [HasOp, HasCNOT, hd, ha]) (by simp [TimedOp.support])
        (by simp [HasOp, HasCNOT, hd, hz]) (by simp [TimedOp.support]),
      wire_eq p (n := 2) (op := .cnot a d) (op' := .idle a) (by omega)
        (by simp [HasOp, HasCNOT, hd, ha]) (by simp [TimedOp.support])
        (by simp [HasOp, Waits, ha]) (by simp [TimedOp.support])]
    simp [TimedOp.rateAfter, TimedOp.rateBefore, frame, hda]
    ring

/-- Basis `Z`: the rate of the line `(1, 0, y + 1)`, `(0, 1, y)`. -/
theorem linkRate_directDiag_Z {p : ℝ} (hp : 0 ≤ p) {y : ℕ} (hy : y < m) :
    linkRate (matchingGraph .Z m T).lab ((circuit .Z m T).faultRate (strength p p))
      s((1, 0, (y : ℤ) + 1), (0, 1, (y : ℤ))) = 14 / 15 * p := by
  set a : Qubit m T := .xa 0 0 ⟨y, hy⟩ with ha
  set v : Qubit m T := .v ⟨0, by omega⟩ ⟨y, hy⟩ with hv
  refine (linkRate_bind_eq ((circuit .Z m T).faultRate_nonneg (strength_nonneg hp hp))
    ({(4, a)} : Finset (ℕ × Qubit m T)) ?_ ?_).trans ?_
  · intro w hw
    rw [mem_singleton] at hw
    subst hw
    simp [link, Qubit.role, ha, Sym2.eq_swap]
  · rintro ⟨n, q⟩ hw hn
    rcases n.eq_zero_or_pos with rfl | hn0
    · exact linkRate_wire_zero hp q
    refine absurd ?_ hn
    simp only [mem_singleton, Prod.mk.injEq]
    cases q <;> simp only [Qubit.role, link_h_eq_some, link_v_eq_some, link_za_eq_some,
      link_xa_Z_eq_some, lag, Sym2.eq_iff, Prod.mk.injEq] at hw <;>
      simp only [ha, reduceCtorEq, and_false, Qubit.xa.injEq, Fin.ext_iff, Fin.val_zero] <;> omega
  · rw [sum_singleton, wire_eq p (n := 3) (op := .idle a) (op' := .cnot a v) (by omega)
        (by simp [HasOp, Waits, ha]) (by simp [TimedOp.support])
        (by simp [HasOp, HasCNOT, hv, ha]) (by simp [TimedOp.support])]
    simp [TimedOp.rateAfter, TimedOp.rateBefore, frame]
    ring

/-- Basis `X`: the rate of the line `(0, 0, y)`, `(0, 1, y)`. -/
theorem linkRate_direct_X {p : ℝ} (hp : 0 ≤ p) {y : ℕ} (hy : y < m) :
    linkRate (matchingGraph .X m T).lab ((circuit .X m T).faultRate (strength p p))
      s((0, 0, (y : ℤ)), (0, 1, (y : ℤ))) = 29 / 15 * p := by
  set d : Qubit m T := .h ⟨y, by omega⟩ 0 with hd
  set a : Qubit m T := .xa 0 ⟨y, by omega⟩ ⟨0, by omega⟩ with ha
  refine (linkRate_bind_eq ((circuit .X m T).faultRate_nonneg (strength_nonneg hp hp))
    ({(1, d), (2, d)} : Finset (ℕ × Qubit m T)) ?_ ?_).trans ?_
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [link, Qubit.role, Qubit.transpose, lag, hd]
  · rintro ⟨n, q⟩ hw hn
    rcases n.eq_zero_or_pos with rfl | hn0
    · exact linkRate_wire_zero hp q
    refine absurd ?_ hn
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    cases q <;> simp only [Qubit.role, Qubit.transpose, link_h_eq_some, link_v_eq_some,
      link_za_eq_some, link_xa_X_eq_some, lag, Sym2.eq_iff, Prod.mk.injEq] at hw <;>
      simp only [hd, reduceCtorEq, and_false, or_false, Qubit.h.injEq, Fin.ext_iff,
        Fin.val_zero] <;> omega
  · rw [sum_insert (by simp), sum_singleton,
      wire_eq p (n := 0) (op := .prep .X d) (op' := .idle d) (by omega) (by simp [HasOp, hd])
        (by simp [TimedOp.support]) (by simp [HasOp, Waits, hd]) (by simp [TimedOp.support]),
      wire_eq p (n := 1) (op := .idle d) (op' := .cnot a d) (by omega) (by simp [HasOp, Waits, hd])
        (by simp [TimedOp.support]) (by simp [HasOp, HasCNOT, hd, ha]) (by simp [TimedOp.support])]
    simp [TimedOp.rateAfter, TimedOp.rateBefore, frame, hd, ha]
    ring

/-- **The faults on the direct lines have total rate `directCoeff b * p`**, exactly. -/
theorem sum_directLinks_eq {p : ℝ} (hp : 0 ≤ p) (hm : 2 ≤ m) :
    ∑ e ∈ directLinks b, linkRate (injGraph b m T).lab
      ((circuit b m T).faultRate (strength p p)) e = directCoeff b * p := by
  cases b
  · have h0 := linkRate_direct_X (m := m) (T := T) hp (y := 0) (by omega)
    have h1 := linkRate_direct_X (m := m) (T := T) hp (y := 1) (by omega)
    rw [directLinks, sum_pair (by decide)]
    refine (congrArg₂ (· + ·) h0 h1).trans ?_
    rw [directCoeff]
    ring
  · have h0 := linkRate_direct_Z (m := m) (T := T) hp (y := 0) (by omega)
    have h1 := linkRate_direct_Z (m := m) (T := T) hp (y := 1) (by omega)
    have h2 := linkRate_directDiag_Z (m := m) (T := T) hp (y := 0) (by omega)
    have h3 := linkRate_directDiag_Z (m := m) (T := T) hp (y := 1) (by omega)
    rw [directLinks, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    refine (congrArg₂ (· + ·) h0 (congrArg₂ (· + ·) h1 (congrArg₂ (· + ·) h2 h3))).trans ?_
    rw [directCoeff]
    ring

theorem directCoeff_pos (b : CheckBasis) : 0 < directCoeff b := by
  cases b <;> norm_num [directCoeff]

theorem directCoeff_le (b : CheckBasis) : directCoeff b ≤ 34 / 5 := by
  cases b <;> norm_num [directCoeff]

end FowlerCircuit
