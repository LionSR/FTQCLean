/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Dem

/-!
# `Z`-type back-propagation through `CNOT` circuits

In a flat circuit made of `CNOT` gates, Pauli gates and Pauli product measurements, a `Z`-type
Pauli operator `Z^v` stays `Z`-type when it is pulled back through the gates: pulling `Z^v` back
through `CNOT(c → t)` adds `v_t` to `v_c`. This file computes these back-propagated vectors and uses
them to evaluate the flip of a `Z`-type measurement caused by a Pauli fault: the fault `E` flips the
measurement of `Z^v` exactly when `E.x ⬝ᵥ w = 1`, where `w` is `v` pulled back from the
measurement to the fault location (Delfosse–Paetznick `2304.05943v2`, Proposition 1, specialised to
`CNOT` circuits).

## Main definitions

* `CircuitInstr.IsZInstr`: the instruction is a `CNOT`, a Pauli gate or a measurement.
* `CircuitInstr.zInstr`: the action of one instruction on a back-propagated `Z` vector.
* `FlatCircuit.zSeg`: the action of a list of instructions.
* `FlatCircuit.zR c s n`: the action of the `n` instructions of `c` starting at step `s`.

## Main results

* `FlatCircuit.toSymp_cliffordAut_inv_ofZ`: `(cliffordAut l)⁻¹ (Z^v)` has the symplectic vector of
  `Z^(zSeg l v)`.
* `FlatCircuit.cliffordBetween_eq_cliffordAut`: `cliffordBetween s s'` is the automorphism of the
  instructions in steps `s, …, s' - 1`.
* `FlatCircuit.pauliFlipVec_apply_of_ofZ`: the flip of a `Z`-type measurement.
* `FlatCircuit.zR_apply`: the closed form of a coordinate of `zR`, as a sum over the `CNOT` gates
  controlled by that coordinate.
-/

open Matrix

namespace CircuitInstr

variable {ι : Type*} [DecidableEq ι]

/-- An instruction through which `Z`-type operators pull back to `Z`-type operators by
`zInstr`: a `CNOT` gate, a Pauli gate or a Pauli product measurement. -/
def IsZInstr : CircuitInstr ι → Prop
  | .gate (.CNOT _ _ _) => True
  | .gate (.pauli _) => True
  | .gate _ => False
  | .mpp _ => True

/-- The action of one instruction on the vector `v` of a `Z`-type operator `Z^v` that is pulled
back through it: `CNOT(c → t)` adds `v_t` to `v_c`; every other instruction acts trivially. -/
def zInstr : CircuitInstr ι → (ι → F2) → (ι → F2)
  | .gate (.CNOT c t _), v => Function.update v c (v c + v t)
  | _, v => v

/-- The contribution of an instruction to coordinate `j` of `zInstr`: `v_t` for `CNOT(j → t)` and
`0` otherwise. -/
def ctrlVal (j : ι) : CircuitInstr ι → (ι → F2) → F2
  | .gate (.CNOT c t _), v => if c = j then v t else 0
  | _, _ => 0

theorem zInstr_apply (instr : CircuitInstr ι) (v : ι → F2) (j : ι) :
    instr.zInstr v j = v j + instr.ctrlVal j v := by
  rcases instr with (g | P)
  · rcases g with (_ | _ | ⟨c, t, h⟩ | _ | _) <;> simp only [zInstr, ctrlVal, add_zero]
    by_cases hc : c = j
    · subst hc; simp
    · simp [Ne.symm hc, hc]
  · simp [zInstr, ctrlVal]

/-- `ctrlVal` vanishes on instructions that are not `CNOT` gates controlled by `j`. -/
theorem ctrlVal_eq_zero_of_forall {instr : CircuitInstr ι} {j : ι}
    (h : ∀ t (hjt : j ≠ t), instr ≠ .gate (.CNOT j t hjt)) (v : ι → F2) :
    instr.ctrlVal j v = 0 := by
  rcases instr with (g | P)
  · rcases g with (_ | _ | ⟨c, t, hct⟩ | _ | _) <;> simp only [ctrlVal]
    by_cases hc : c = j
    · subst hc; exact absurd rfl (h t hct)
    · simp [hc]
  · rfl

theorem ctrlVal_cnot_self {j t : ι} (h : j ≠ t) (v : ι → F2) :
    (CircuitInstr.gate (.CNOT j t h)).ctrlVal j v = v t := by
  simp [ctrlVal]

/-- Pulling `Z^v` back through a `Z`-instruction gives `Z^(zInstr v)`, up to a phase. -/
theorem toSymp_toPauliAut_inv_ofZ [Fintype ι] {instr : CircuitInstr ι} (hinstr : instr.IsZInstr)
    (v : ι → F2) :
    ((instr.toPauliAut)⁻¹ (Pauli.ofZ v : Pauli ι)).toSymp =
      (Pauli.ofZ (instr.zInstr v) : Pauli ι).toSymp := by
  rcases instr with (g | P)
  · rcases g with (j | j | ⟨c, t, h⟩ | ⟨a, b, h⟩ | Q)
    · exact hinstr.elim
    · exact hinstr.elim
    · have hfix : PauliAut.cnot c t h (Pauli.ofZ (Function.update v c (v c + v t))) =
          Pauli.ofZ v := by
        rw [PauliAut.cnot_apply]
        ext i
        · by_cases hi : i = t <;> simp [Pauli.cnotFun, GenPauli.ofZ, hi]
        · by_cases hi : i = c
          · subst hi
            simp [Pauli.cnotFun, GenPauli.ofZ, h.symm, add_assoc, CharTwo.add_self_eq_zero]
          · simp [Pauli.cnotFun, GenPauli.ofZ, Function.update_apply, hi]
        · rfl
      change ((PauliAut.cnot c t h)⁻¹ (Pauli.ofZ v)).toSymp = _
      rw [← hfix, PauliAut.inv_apply_apply]
      rfl
    · exact hinstr.elim
    · change ((PauliAut.inner Q)⁻¹ (Pauli.ofZ v)).toSymp = (Pauli.ofZ v).toSymp
      set R := (PauliAut.inner Q)⁻¹ (Pauli.ofZ v)
      have hR : PauliAut.inner Q R = Pauli.ofZ v := PauliAut.apply_inv_apply _ _
      rcases F2.eq_zero_or_eq_one (Symp.form Q.toSymp R.toSymp) with h0 | h1
      · rw [← hR, PauliAut.inner_apply_of_form_eq_zero h0]
      · rw [← hR, PauliAut.inner_apply_of_form_eq_one h1, GenPauli.toSymp_neg]
  · change ((1 : PauliAut ι)⁻¹ (Pauli.ofZ v)).toSymp = _
    rw [inv_one, PauliAut.one_apply]
    rfl

end CircuitInstr

namespace FlatCircuit

variable {ι : Type*} [DecidableEq ι]

open CircuitInstr

/-- The vector `w` such that `Z^v`, pulled back through the instruction list `l` (from its end to
its start), is `Z^w` up to a phase. -/
def zSeg (l : FlatCircuit ι) (v : ι → F2) : ι → F2 :=
  l.foldr zInstr v

@[simp] theorem zSeg_nil (v : ι → F2) : zSeg ([] : FlatCircuit ι) v = v := rfl

@[simp] theorem zSeg_cons (instr : CircuitInstr ι) (l : FlatCircuit ι) (v : ι → F2) :
    zSeg (instr :: l) v = instr.zInstr (zSeg l v) := rfl

theorem zSeg_append (l₁ l₂ : FlatCircuit ι) (v : ι → F2) :
    zSeg (l₁ ++ l₂) v = zSeg l₁ (zSeg l₂ v) := by
  simp [zSeg, List.foldr_append]

/-- **`Z`-type back-propagation through a `CNOT` circuit**: `(cliffordAut l)⁻¹ (Z^v)` has the
symplectic vector of `Z^(zSeg l v)`. -/
theorem toSymp_cliffordAut_inv_ofZ [Fintype ι] (l : FlatCircuit ι)
    (hl : ∀ instr ∈ l, instr.IsZInstr) (v : ι → F2) :
    ((cliffordAut l)⁻¹ (Pauli.ofZ v : Pauli ι)).toSymp =
      (Pauli.ofZ (zSeg l v) : Pauli ι).toSymp := by
  induction l with
  | nil => simp
  | cons instr l ih =>
    have hl' : ∀ i ∈ l, i.IsZInstr := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    rw [cliffordAut_cons, _root_.mul_inv_rev, PauliAut.mul_apply, PauliAut.toSymp_apply, ih hl',
      ← PauliAut.toSymp_apply, zSeg_cons,
      toSymp_toPauliAut_inv_ofZ (hl instr List.mem_cons_self)]

/-- `cliffordBetween s s'` is the automorphism of the instructions in steps `s, …, s' - 1`. -/
theorem cliffordBetween_eq_cliffordAut [Fintype ι] (c : FlatCircuit ι) {s s' : ℕ} (h : s ≤ s') :
    c.cliffordBetween s s' = cliffordAut ((c.drop s).take (s' - s)) := by
  have htake : c.take s' = c.take s ++ (c.drop s).take (s' - s) := by
    conv_lhs => rw [show s' = s + (s' - s) by omega]
    exact List.take_add ..
  simp only [cliffordBetween, cliffordPrefix, htake, cliffordAut_append, mul_assoc,
    mul_inv_cancel, mul_one]

omit [DecidableEq ι] in
/-- The symplectic form of an arbitrary Pauli operator `E` against `Z^w` is `E.x ⬝ᵥ w`. -/
theorem form_toSymp_ofZ [Fintype ι] (E : Pauli ι) (w : ι → F2) :
    Symp.form E.toSymp (Pauli.ofZ w : Pauli ι).toSymp = E.x ⬝ᵥ w := by
  rw [Symp.form_apply]
  simp [GenPauli.toSymp_ofZ]

/-- **Flip of a `Z`-type measurement**: in a circuit of `Z`-instructions, a Pauli fault `E` before
step `s` flips the measurement `m` of `Z^v` by `E.x ⬝ᵥ w`, where `w` is `v` pulled back through the
instructions between `s` and the measurement. -/
theorem pauliFlipVec_apply_of_ofZ [Fintype ι] (c : FlatCircuit ι) (hc : ∀ instr ∈ c, instr.IsZInstr)
    (s : Fin (c.length + 1)) (E : Pauli ι) (m : Fin c.numMeas) {v : ι → F2}
    (hm : c.measPauli m = (Pauli.ofZ v : Pauli ι)) :
    c.pauliFlipVec s E m =
      if s.val ≤ (c.measStep m).val then
        E.x ⬝ᵥ zSeg ((c.drop s.val).take ((c.measStep m).val - s.val)) v
      else 0 := by
  unfold pauliFlipVec
  split_ifs with hle
  · set l := (c.drop s.val).take ((c.measStep m).val - s.val)
    have hl : ∀ instr ∈ l, instr.IsZInstr := fun i hi =>
      hc i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
    rw [cliffordBetween_eq_cliffordAut c hle, hm]
    have h := PauliAut.form_toSymp_apply (cliffordAut l)⁻¹ (cliffordAut l E)
      (Pauli.ofZ v : Pauli ι)
    rw [PauliAut.inv_apply_apply, toSymp_cliffordAut_inv_ofZ l hl v, form_toSymp_ofZ] at h
    exact h.symm
  · rfl

/-- The pull-back of `Z^v` through the `n` instructions of `c` starting at step `s`. -/
def zR (c : FlatCircuit ι) (s n : ℕ) (v : ι → F2) : ι → F2 :=
  zSeg ((c.drop s).take n) v

@[simp] theorem zR_zero (c : FlatCircuit ι) (s : ℕ) (v : ι → F2) : c.zR s 0 v = v := by
  simp [zR]

theorem zR_succ (c : FlatCircuit ι) {s : ℕ} (hs : s < c.length) (n : ℕ) (v : ι → F2) :
    c.zR s (n + 1) v = (c[s]'hs).zInstr (c.zR (s + 1) n v) := by
  simp only [zR, List.drop_eq_getElem_cons hs, List.take_succ_cons, zSeg_cons]

theorem zR_of_length_le (c : FlatCircuit ι) {s : ℕ} (hs : c.length ≤ s) (n : ℕ)
    (v : ι → F2) : c.zR s n v = v := by
  simp [zR, List.drop_eq_nil_of_le hs]

/-- The contribution of step `i` of `c` to coordinate `j` of a pull-back ending at step
`s + n`. -/
def ctrlStep (c : FlatCircuit ι) (j : ι) (e : ℕ) (v : ι → F2) (i : ℕ) : F2 :=
  if h : i < c.length then (c[i]'h).ctrlVal j (c.zR (i + 1) (e - i - 1) v) else 0

/-- **Closed form of a coordinate of `zR`**: coordinate `j` of the pull-back of `Z^v` through
steps `s, …, s + n - 1` is `v_j` plus, for every `CNOT(j → t)` at a step `i` in this range, the
coordinate `t` of the pull-back through the later steps `i + 1, …, s + n - 1`. -/
theorem zR_apply (c : FlatCircuit ι) (s n : ℕ) (v : ι → F2) (j : ι) :
    c.zR s n v j = v j + ∑ i ∈ Finset.range n, c.ctrlStep j (s + n) v (s + i) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    by_cases hs : s < c.length
    · have h1 : ∑ i ∈ Finset.range n, c.ctrlStep j (s + 1 + n) v (s + 1 + i) =
          ∑ i ∈ Finset.range n, c.ctrlStep j (s + (n + 1)) v (s + (i + 1)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [show s + 1 + n = s + (n + 1) by omega, show s + 1 + i = s + (i + 1) by omega]
      have h2 : (c[s]'hs).ctrlVal j (c.zR (s + 1) n v) =
          c.ctrlStep j (s + (n + 1)) v (s + 0) := by
        simp only [ctrlStep, add_zero, dite_eq_left hs]
        congr 2
        omega
      rw [zR_succ c hs, zInstr_apply, ih (s + 1), Finset.sum_range_succ', add_assoc, h1, h2]
    · push Not at hs
      rw [zR_of_length_le c hs, left_eq_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [ctrlStep, show ¬ s + i < c.length by omega]

/-- If no step in `s, …, s + n - 1` is a `CNOT` controlled by `j`, the coordinate `j` of the
pull-back is unchanged. -/
theorem zR_apply_of_not_ctrl (c : FlatCircuit ι) (s n : ℕ) (v : ι → F2) (j : ι)
    (h : ∀ i (hi : i < c.length), s ≤ i → i < s + n →
      ∀ t (hjt : j ≠ t), c[i]'hi ≠ .gate (.CNOT j t hjt)) :
    c.zR s n v j = v j := by
  rw [zR_apply, add_eq_left]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hin := Finset.mem_range.1 hi
  unfold ctrlStep
  split_ifs with hlt
  · exact ctrlVal_eq_zero_of_forall (h _ hlt (by omega) (by omega)) _
  · rfl

end FlatCircuit
