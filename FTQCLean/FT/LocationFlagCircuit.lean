/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocationFlagEC

/-!
# The flagged measurement circuit of one Pauli operator

Chao and Reichardt measure a Pauli operator `M = P_0 ⊗ ⋯ ⊗ P_{w-1}` of weight `w` with one
ancilla `a` and one flag qubit `f`:

* prepare `a` in `|+⟩` and `f` in `|0⟩`;
* apply the controlled Paulis `C(a → P_k)` on the data qubits `pos k`, `k = 0, …, w - 1`, and the
  two flag gates `CNOT(a → f)` right after gate `0` and right after gate `w - 2`;
* measure `a` in the `X` basis (the outcome) and `f` in the `Z` basis (the flag).

A single `X` fault on the ancilla between the two flag gates spreads to a data error of weight up
to `w - 2` (a hook), but it also reaches exactly one of the flag gates and flips the flag. An `X`
fault before the first or after the second flag gate reaches both or neither of them, leaves the
flag unchanged, and spreads to a data error that equals `M` times an error of weight at most one.

This file sets up the circuit in the Pauli-frame model of `FTQCLean.FT.FrameGadgets` and proves
the *flag property* `PauliFrame.LocationFlagGadget.IsFlagStep` of `FTQCLean.FT.LocationFlagEC` for
it: with at most one fault the data error modulo `M` has weight at most one unless the flag is
raised, and a flagged error is a suffix `P_{j+1} ⋯ P_{w-1}` (or none) together with a single-qubit
error on the data qubit of gate `j` (`LocationFlagCircuit.hookSet`).

## The fault model

The fault locations (`PauliFrame.FLoc`) are the two preparations, the `w` controlled gates, the
two flag gates and the two measurements. A location fault (`PauliFrame.LocFault`) has an ancilla
part (`X` and `Z` components `0`, `1`; for a measurement, component `0` is the outcome flip) and a
part on the second qubit of the location (`X` and `Z` components `2`, `3`: the data qubit of a
controlled gate, the flag qubit of a flag gate or of the flag preparation). Pauli faults propagate
linearly through Clifford circuits, so the data error, the outcome flip and the flag of a fault
path are the sums over its locations of the effects of the single location faults (`dataEff`,
`bitEff`, `flagEff`). The effect of a single fault follows from the propagation rules: `X` on `a`
is copied to `P_k` on the data by every later controlled gate and to `X` on `f` by every later flag
gate; `Z` on `f` is copied to `Z` on `a` by every later flag gate; `Z` on `a` flips the outcome; and
a data error at `pos k` met by gate `k` flips the outcome when it anticommutes with `P_k`. The
number of faults is the number of locations with a nontrivial fault.

## Main definitions

* `PauliFrame.LocationFlagCircuit`: the flagged measurement circuit of `push pos ctrl`.
* `PauliFrame.LocationFlagCircuit.gadget`: the circuit as a flagged measurement gadget.
* `PauliFrame.LocationFlagCircuit.hookSet`: the flagged errors.

## Main statements

* `PauliFrame.LocationFlagCircuit.isFlagStep`: the flag property, for every weight `w ≥ 2`.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329, Figure 1.
-/

open Finset

namespace PauliFrame

section LocationFlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- The fault locations of the flagged circuit of a weight-`w` operator. -/
inductive FLoc (w : ℕ) where
  /-- The preparation of the ancilla in `|+⟩`. -/
  | prepA
  /-- The preparation of the flag in `|0⟩`. -/
  | prepF
  /-- The controlled Pauli `k` on the data. -/
  | gate (k : Fin w)
  /-- Flag gate `i` (after gate `0` for `i = 0`, after gate `w - 2` for `i = 1`). -/
  | cnot (i : Fin 2)
  /-- The `X`-basis measurement of the ancilla. -/
  | measA
  /-- The `Z`-basis measurement of the flag. -/
  | measF
  deriving DecidableEq, Fintype

/-- A local fault: components `0`, `1` are the `X`, `Z` parts on the ancilla (component `0` is the
flip of a measurement outcome); components `2`, `3` are the `X`, `Z` parts on the second qubit of
the location. -/
abbrev LocFault := Fin 4 → F2

/-- The flag gate `i` comes right after controlled gate `cnotAfter w i`. -/
def cnotAfter (w : ℕ) : Fin 2 → ℕ := ![0, w - 2]

/-- The controlled gates after gate `n`: the indicator of `{k | n < k}`. -/
def sufN (n : ℕ) : Fin w → F2 := fun k => if n < k.val then 1 else 0

/-- The single-qubit Pauli `X^u Z^v` on gate qubit `j`. -/
def single1 (j : Fin w) (u v : F2) : Symp (Fin w) F2 := Symp.mk (Pi.single j u) (Pi.single j v)

/-- A Pauli on one gate lands on the data qubit of that gate. -/
theorem push_single1 {ι : Type*} [DecidableEq ι] (pos : Fin w → ι) (k : Fin w) (u v : F2) :
    push pos (single1 k u v) = Symp.mk (Pi.single (pos k) u) (Pi.single (pos k) v) := by
  apply Symp.ext_xz <;> funext i <;> simp only [x_push, z_push] <;>
    simp [single1, Pi.single_apply, eq_comm]

/-- The flag flip of a single location fault. -/
def flagEff : FLoc w → LocFault → F2
  | .prepF, v => v 2
  | .gate j, v => if 0 < j.val ∧ j.val ≤ w - 2 then v 0 else 0
  | .cnot i, v => v 2 + if i = 0 then v 0 else 0
  | .measF, v => v 0
  | _, _ => 0

/-- The outcome flip of a single location fault. -/
def bitEff : FLoc w → LocFault → F2
  | .prepA, v => v 1
  | .gate _, v => v 1
  | .cnot i, v => v 1 + if i = 0 then v 3 else 0
  | .measA, v => v 0
  | _, _ => 0

/-- **The flagged measurement circuit** of the Pauli operator `push pos ctrl`: the controlled
gate `k` applies the single-qubit Pauli `ctrl` restricted to `k` on the data qubit `pos k`. -/
structure LocationFlagCircuit (ι : Type*) (w : ℕ) where
  /-- The data qubit of each controlled gate. -/
  pos : Fin w → ι
  /-- Each data qubit is touched by at most one gate. -/
  pos_injective : Function.Injective pos
  /-- The single-qubit Pauli applied by each controlled gate. -/
  ctrl : Symp (Fin w) F2

namespace LocationFlagCircuit

variable (C : LocationFlagCircuit ι w)

/-- The measured Pauli operator. -/
def pauli : Symp ι F2 := push C.pos C.ctrl

/-- The data error of a single location fault. -/
def dataEff : FLoc w → LocFault → Symp ι F2
  | .prepA, v => v 0 • C.pauli
  | .gate j, v =>
      v 0 • push C.pos (mask (sufN j.val) C.ctrl) + push C.pos (single1 j (v 2) (v 3))
  | .cnot i, v => v 0 • push C.pos (mask (sufN (cnotAfter w i)) C.ctrl)
  | _, _ => 0

/-- The flagged circuit as a flagged measurement gadget: a branch assigns a local fault to every
location. -/
def gadget : LocationFlagGadget ι (FLoc w → LocFault) where
  out e φ := e + ∑ L, C.dataEff L (φ L)
  bit e φ := Symp.form e C.pauli + ∑ L, bitEff L (φ L)
  flag φ := ∑ L, flagEff L (φ L)
  faults φ := (univ.filter fun L => φ L ≠ 0).card

/-- The flagged errors: none; the suffix `P_1 ⋯ P_{w-1}` (an `X` fault on the ancilla right after
the first flag gate); or, for `0 < j ≤ w - 2`, the suffix `P_{j+1} ⋯ P_{w-1}` together with a
single-qubit error on the data qubit `pos j` (a fault on gate `j` whose ancilla part spreads). -/
def hookSet : Set (Symp ι F2) :=
  {g | g = 0 ∨ g = push C.pos (mask (sufN 0) C.ctrl) ∨
    ∃ (j : Fin w) (u v : F2), 0 < j.val ∧ j.val ≤ w - 2 ∧
      g = push C.pos (mask (sufN j.val) C.ctrl) + push C.pos (single1 j u v)}

omit [Fintype ι] in
theorem dataEff_zero (L : FLoc w) : C.dataEff L 0 = 0 := by
  cases L <;> simp [dataEff, single1]

theorem flagEff_zero (L : FLoc w) : flagEff L 0 = 0 := by
  cases L <;> simp [flagEff]

theorem bitEff_zero (L : FLoc w) : bitEff L 0 = 0 := by
  cases L <;> simp [bitEff]

/-- With at most one fault, a fault path is trivial or a single location fault. -/
theorem eq_zero_or_single {φ : FLoc w → LocFault}
    (h : (univ.filter fun L => φ L ≠ 0).card ≤ 1) :
    (∀ L, φ L = 0) ∨ ∃ L₀, φ L₀ ≠ 0 ∧ ∀ L, L ≠ L₀ → φ L = 0 := by
  by_cases h0 : ∀ L, φ L = 0
  · exact Or.inl h0
  · push Not at h0
    obtain ⟨L₀, hL₀⟩ := h0
    refine Or.inr ⟨L₀, hL₀, fun L hL => ?_⟩
    by_contra hne
    exact hL (Finset.card_le_one.1 h L (by simp [hne]) L₀ (by simp [hL₀]))

/-- A sum over locations of effects vanishing at the trivial fault reduces to one location. -/
theorem sum_single {α : Type*} [AddCommMonoid α] (f : FLoc w → LocFault → α)
    (hf : ∀ L, f L 0 = 0) {φ : FLoc w → LocFault} {L₀ : FLoc w}
    (hz : ∀ L, L ≠ L₀ → φ L = 0) : ∑ L, f L (φ L) = f L₀ (φ L₀) :=
  Finset.sum_eq_single L₀ (fun L _ hL => by rw [hz L hL, hf]) (fun h => absurd (mem_univ _) h)

theorem sum_zero {α : Type*} [AddCommMonoid α] (f : FLoc w → LocFault → α)
    (hf : ∀ L, f L 0 = 0) {φ : FLoc w → LocFault} (hz : ∀ L, φ L = 0) :
    ∑ L, f L (φ L) = 0 :=
  Finset.sum_eq_zero fun L _ => by rw [hz L, hf]

omit [Fintype ι] [DecidableEq ι] in
theorem x_mask (a : Fin w → F2) (v : Symp (Fin w) F2) (k : Fin w) :
    Symp.x (mask a v) k = a k * Symp.x v k := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem z_mask (a : Fin w → F2) (v : Symp (Fin w) F2) (k : Fin w) :
    Symp.z (mask a v) k = a k * Symp.z v k := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem mask_inl (a : Fin w → F2) (v : Symp (Fin w) F2) (k : Fin w) :
    mask a v (Sum.inl k) = a k * v (Sum.inl k) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem mask_inr (a : Fin w → F2) (v : Symp (Fin w) F2) (k : Fin w) :
    mask a v (Sum.inr k) = a k * v (Sum.inr k) := rfl

/-- A Pauli on the gate qubits supported on gate `j` lands on at most one data qubit. -/
theorem weight_push_le_one {s : Symp (Fin w) F2} (j : Fin w)
    (h : ∀ k, k ≠ j → Symp.x s k = 0 ∧ Symp.z s k = 0) : Symp.weight (push C.pos s) ≤ 1 :=
  (weight_push_le _ _).trans ((weight_le_card_of_forall {j} fun k hk =>
    h k (by simpa using hk)).trans (by simp))

omit [Fintype ι] in
/-- The suffix after gate `0` is `M` times the gate-`0` part. -/
theorem push_mask_sufN_zero (hw : 0 < w) :
    push C.pos (mask (sufN 0) C.ctrl) =
      C.pauli + push C.pos (mask (Pi.single (⟨0, hw⟩ : Fin w) 1) C.ctrl) := by
  have h : sufN (w := w) 0 = (fun _ => 1) + Pi.single (⟨0, hw⟩ : Fin w) 1 := by
    funext k
    by_cases hk : k = ⟨0, hw⟩
    · subst hk
      simp [sufN]
      rfl
    · have hk' : 0 < k.val := by
        rcases Nat.eq_zero_or_pos k.val with h0 | h0
        · exact absurd (Fin.ext h0) hk
        · exact h0
      simp [sufN, hk', hk]
  rw [h, mask_add_left, mask_const, one_smul, map_add, pauli]

/-- After the last gate no gate follows. -/
theorem sufN_last {n : ℕ} (hn : w ≤ n + 1) : sufN (w := w) n = 0 := by
  funext k
  have : ¬ n < k.val := by omega
  simp [sufN, this]

theorem single1_supp (j : Fin w) (u v : F2) :
    ∀ k, k ≠ j → Symp.x (single1 j u v) k = 0 ∧ Symp.z (single1 j u v) k = 0 := by
  intro k hk
  simp [single1, hk]

omit [Fintype ι] in
theorem push_single1_zero (j : Fin w) : push C.pos (single1 j 0 0) = 0 := by
  simp [single1]

omit [Fintype ι] in
/-- The trivial error is a flagged error. -/
theorem zero_mem_hookSet : (0 : Symp ι F2) ∈ C.hookSet := Or.inl rfl

omit [Fintype ι] in
/-- Every flagged error is a multiple of a suffix plus a single-qubit error on the data qubit
before the suffix. -/
theorem exists_of_mem_hookSet (hw : 0 < w) {g : Symp ι F2} (hg : g ∈ C.hookSet) :
    ∃ (j : Fin w) (c u v : F2),
      g = c • push C.pos (mask (sufN j.val) C.ctrl) + push C.pos (single1 j u v) := by
  rcases hg with rfl | rfl | ⟨j, u, v, -, -, rfl⟩
  · exact ⟨⟨0, hw⟩, 0, 0, 0, by rw [zero_smul, push_single1_zero, add_zero]⟩
  · exact ⟨⟨0, hw⟩, 1, 0, 0, by rw [one_smul, push_single1_zero, add_zero]⟩
  · exact ⟨j, 1, u, v, by rw [one_smul]⟩

theorem f2_eq_one_of_ne_zero : ∀ x : F2, x ≠ 0 → x = 1 := by decide

/-- **The flag property of the flagged circuit** (Chao–Reichardt): a fault-free run measures `M`
without disturbing the data and without a flag; with one fault the data error is `M` times an
error of weight at most one unless the flag is raised, and a flagged error lies in `hookSet`. -/
theorem isFlagStep (hw : 2 ≤ w) : C.gadget.IsFlagStep C.pauli C.hookSet := by
  have hw0 : 0 < w := by omega
  refine ⟨fun e φ h0 => ?_, fun e φ h1 => ?_⟩
  · have hz : ∀ L, φ L = 0 := by
      intro L
      by_contra hL
      have : L ∈ univ.filter fun L => φ L ≠ 0 := by simp [hL]
      have h0' : (univ.filter fun L => φ L ≠ 0).card = 0 := h0
      rw [Finset.card_eq_zero] at h0'
      rw [h0'] at this
      exact absurd this (Finset.notMem_empty _)
    refine ⟨⟨0, ?_⟩, ?_, ?_⟩
    · change e + ∑ L, C.dataEff L (φ L) = _
      rw [sum_zero _ C.dataEff_zero hz, zero_smul]
    · change Symp.form e C.pauli + ∑ L, bitEff L (φ L) = _
      rw [sum_zero _ bitEff_zero hz, add_zero]
    · exact sum_zero _ flagEff_zero hz
  · rcases eq_zero_or_single h1 with hz | ⟨L₀, hL₀, hz⟩
    · refine ⟨0, 0, ?_, fun _ => by simp, fun hf => ?_⟩
      · change e + ∑ L, C.dataEff L (φ L) = _
        rw [sum_zero _ C.dataEff_zero hz, zero_smul, add_zero, add_zero]
      · exact absurd (sum_zero _ flagEff_zero hz) hf
    · have hout : C.gadget.out e φ = e + C.dataEff L₀ (φ L₀) := by
        change e + ∑ L, C.dataEff L (φ L) = _
        rw [sum_single _ C.dataEff_zero hz]
      have hfl : C.gadget.flag φ = flagEff L₀ (φ L₀) := sum_single _ flagEff_zero hz
      have hfa : C.gadget.faults φ = 1 := by
        refine le_antisymm h1 ?_
        change 0 < (univ.filter fun L => φ L ≠ 0).card
        exact Finset.card_pos.2 ⟨L₀, by simp [hL₀]⟩
      rw [hout, hfl, hfa]
      set v := φ L₀
      -- the trivial data error, for faults that do not touch the data
      have triv : ∀ (a : F2), C.dataEff L₀ v = a • C.pauli →
          ∃ (a : F2) (g : Symp ι F2), e + C.dataEff L₀ v = e + a • C.pauli + g ∧
            (flagEff L₀ v = 0 → Symp.weight g ≤ 1) ∧ (flagEff L₀ v ≠ 0 → g ∈ C.hookSet) :=
        fun a ha => ⟨a, 0, by rw [ha, add_zero], fun _ => by simp,
          fun _ => C.zero_mem_hookSet⟩
      cases L₀ with
      | prepA => exact triv (v 0) rfl
      | prepF => exact triv 0 (by simp [dataEff])
      | measA => exact triv 0 (by simp [dataEff])
      | measF => exact triv 0 (by simp [dataEff])
      | gate j =>
        by_cases hc : 0 < j.val ∧ j.val ≤ w - 2
        · have hfj : flagEff (FLoc.gate (w := w) j) v = v 0 := by simp [flagEff, hc]
          refine ⟨0, C.dataEff (FLoc.gate j) v, by rw [zero_smul, add_zero], fun hf => ?_,
            fun hf => Or.inr (Or.inr ⟨j, v 2, v 3, hc.1, hc.2, ?_⟩)⟩
          swap
          · rw [hfj] at hf
            change v 0 • push C.pos (mask (sufN j.val) C.ctrl) +
              push C.pos (single1 j (v 2) (v 3)) = _
            rw [f2_eq_one_of_ne_zero _ hf, one_smul]
          rw [hfj] at hf
          change Symp.weight (v 0 • push C.pos (mask (sufN j.val) C.ctrl) +
            push C.pos (single1 j (v 2) (v 3))) ≤ 1
          rw [hf, zero_smul, zero_add]
          exact C.weight_push_le_one j (single1_supp j _ _)
        · have hfj : flagEff (FLoc.gate (w := w) j) v = 0 := by simp [flagEff, hc]
          refine (?_ : ∃ (a : F2) (g : Symp ι F2), _ ∧ Symp.weight g ≤ 1).elim
            fun a ⟨g, hg, hw'⟩ => ⟨a, g, hg, fun _ => hw', fun hf => absurd hfj hf⟩
          rcases Nat.eq_zero_or_pos j.val with hj0 | hj0
          · have hj : j = ⟨0, hw0⟩ := Fin.ext hj0
            subst hj
            refine ⟨v 0, push C.pos (v 0 • mask (Pi.single (⟨0, hw0⟩ : Fin w) 1) C.ctrl +
              single1 ⟨0, hw0⟩ (v 2) (v 3)), ?_, ?_⟩
            · change e + (v 0 • push C.pos (mask (sufN 0) C.ctrl) +
                push C.pos (single1 ⟨0, hw0⟩ (v 2) (v 3))) = _
              rw [C.push_mask_sufN_zero hw0, map_add, map_smul, smul_add]
              abel
            · refine C.weight_push_le_one ⟨0, hw0⟩ fun k hk => ?_
              have h1 := single1_supp (⟨0, hw0⟩ : Fin w) (v 2) (v 3) k hk
              simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, x_mask, z_mask,
                Pi.single_apply, hk, ite_false, zero_mul, smul_zero, h1.1, h1.2, add_zero,
                and_self]
          · have hlast : w ≤ j.val + 1 := by omega
            refine ⟨0, push C.pos (single1 j (v 2) (v 3)), ?_,
              C.weight_push_le_one j (single1_supp j _ _)⟩
            change e + (v 0 • push C.pos (mask (sufN j.val) C.ctrl) +
              push C.pos (single1 j (v 2) (v 3))) = _
            rw [sufN_last hlast]
            simp [mask]
      | cnot i =>
        have hw1 : w - 2 < w := by omega
        by_cases hfi : flagEff (FLoc.cnot (w := w) i) v = 0
        · refine (?_ : ∃ (a : F2) (g : Symp ι F2), _ ∧ Symp.weight g ≤ 1).elim
            fun a ⟨g, hg, hw'⟩ => ⟨a, g, hg, fun _ => hw', fun hf => absurd hfi hf⟩
          fin_cases i
          · refine ⟨v 0, v 0 • push C.pos (mask (Pi.single (⟨0, hw0⟩ : Fin w) 1) C.ctrl), ?_, ?_⟩
            · change e + v 0 • push C.pos (mask (sufN (cnotAfter w 0)) C.ctrl) = _
              rw [show cnotAfter w 0 = 0 from rfl, C.push_mask_sufN_zero hw0, smul_add]
              f2_abel
            · rw [← map_smul]
              refine C.weight_push_le_one ⟨0, hw0⟩ fun k hk => ?_
              simp [mask_inl, mask_inr, hk]
          · refine ⟨0, v 0 • push C.pos (mask (sufN (w - 2)) C.ctrl), ?_, ?_⟩
            · change e + v 0 • push C.pos (mask (sufN (cnotAfter w 1)) C.ctrl) = _
              rw [zero_smul, add_zero]
              rfl
            · rw [← map_smul]
              refine C.weight_push_le_one ⟨w - 2 + 1, by omega⟩ fun k hk => ?_
              have hk' : ¬ w - 2 < k.val := by
                intro hlt
                exact hk (Fin.ext (by have := k.isLt; simp; omega))
              simp [mask_inl, mask_inr, sufN, hk']
        · refine ⟨0, v 0 • push C.pos (mask (sufN (cnotAfter w i)) C.ctrl), by
            rw [zero_smul, add_zero]; rfl, fun hf => absurd hf hfi, fun _ => ?_⟩
          by_cases hv : v 0 = 0
          · exact Or.inl (by rw [hv, zero_smul])
          rw [f2_eq_one_of_ne_zero _ hv, one_smul]
          fin_cases i
          · exact Or.inr (Or.inl rfl)
          · by_cases hw2 : w - 2 = 0
            · exact Or.inr (Or.inl (by simp only [cnotAfter]; rw [hw2]; rfl))
            · exact Or.inr (Or.inr ⟨⟨w - 2, hw1⟩, 0, 0, by simp; omega, le_rfl,
                by rw [push_single1_zero, add_zero]; rfl⟩)

end LocationFlagCircuit

end LocationFlagCircuit

end PauliFrame
