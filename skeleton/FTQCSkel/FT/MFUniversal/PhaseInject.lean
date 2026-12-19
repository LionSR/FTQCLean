/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadDef

/-!
# Magic state injection without measurement (Section 15.3.1)

Gottesman, Section 15.3.1 (p. 288): in a magic state injection gadget for a `C₃` gate, a
Clifford group operation is conditioned on a classical measurement outcome; without
measurement the outcome is a bit, and after one level of encoding a block of the repetition
code whose copy `i` controls the gate on the qubit `i` (`MFGad.gadL_cphase`).

This file writes the injection of the gate `T = diag(1, e^{iπ/4})` as locations of a circuit
with classical wires: with the ancilla `a` in the state `T|+⟩`, the `CNOT` from the data qubit
`q` to `a`, the copy of `a` onto a fresh bit `c`, and the phase gate on `q` controlled by `c`.
Every product of Kraus operators of the ideal channels of these locations is the gate `T` on
`q` times an operator on `a` and `c`: the data qubit undergoes `T` whatever is read.

## Main definitions

* `MFGad.tM`, `MFGad.tState`, `MFGad.prepT`: the gate `T`, the state `T|+⟩`, its preparation.
* `MFGad.phaseL`: the phase gate as a location.
* `MFGad.injL`: the locations of the injection, after the preparation of the magic state.

## Main statements

* `MFGad.mem_mfDom_of_mem_injL`: the locations of the injection have measurement-free gadgets.
* `MFGad.exists_injT_eq`: the injection is the gate `T` on the data qubit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Section 13.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [DecidableEq W]

/-- **The gate `T = diag(1, e^{iπ/4})`.** -/
noncomputable def tM : Matrix F2 F2 ℂ :=
  Matrix.diagonal fun x => if x = 1 then Complex.exp (↑(Real.pi / 4) * Complex.I) else 1

/-- **The magic state `T|+⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2`** of the qubit `a`. -/
noncomputable def tState (a : W) (s : Lab ({a} : Finset W)) : ℂ :=
  (if s.val a = 1 then Complex.exp (↑(Real.pi / 4) * Complex.I) else 1) / ((√2 : ℝ) : ℂ)

/-- **The preparation of the qubit `a` in the magic state `T|+⟩`.** -/
noncomputable def prepT (a : W) : WLoc W := WLoc.prep {a} (tState a)

/-- **The phase gate `S` on the qubit `q`.** -/
def phaseL (q : W) : WLoc W := WLoc.cphase none q 1

/-- **The injection of the gate `T` on the qubit `q`** (Gottesman, Sections 13.3, 15.3.1) from
the magic state on the qubit `a`, through the bit `c`: the reset of `c`, the `CNOT` from `q`
to `a`, the copy of `a` onto `c`, and the phase gate on `q` controlled by `c`. -/
def injL (q a c : W) : List (WLoc W) :=
  [WLoc.reset c, WLoc.cnot q a, WLoc.copy a c, WLoc.cphase (some c) q 1]

/-- The copy of the injection writes onto the bit reset at its beginning. -/
theorem copyFresh_injL {q a c : W} (hqc : q ≠ c) (hac : a ≠ c) : CopyFresh (injL q a c) := by
  intro l q' c' h
  rcases l with _ | _ | _ | _ | l
  · simp [injL] at h
  · simp [injL] at h
  · simp only [injL, List.getD_cons_succ, List.getD_cons_zero, WLoc.copy.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨0, by norm_num, rfl, fun m h1 h2 => ?_⟩
    obtain rfl : m = 1 := by omega
    simp [injL, WLoc.supp, hqc.symm, hac.symm]
  · simp [injL] at h
  · simp [injL] at h

/-- The values of a single wire are the elements of `F2`. -/
def labSingleEquiv (a : W) : Lab ({a} : Finset W) ≃ F2 where
  toFun s := s.val a
  invFun x := labOf {a} fun _ => x
  left_inv s := labOf_eq_iff.2 fun w hw => by rw [Finset.mem_singleton.1 hw]
  right_inv x := by simp [labOf]

variable [Fintype W]

/-- The magic state is normalized. -/
theorem sum_normSq_tState (a : W) : ∑ s, Complex.normSq (tState a s) = 1 := by
  have h : ∀ s, Complex.normSq (tState a s) = 1 / 2 := fun s => by
    rw [tState, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    split_ifs
    · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    · rw [Complex.normSq_one]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_congr (labSingleEquiv a)]
  norm_num

/-- The preparation of a qubit in the magic state is well typed. -/
theorem prepT_ok {bit : W → Bool} {a : W} (ha : bit a = false) : (prepT a).Ok bit :=
  ⟨fun w hw => by rw [Finset.mem_singleton.1 hw]; exact ha, sum_normSq_tState a⟩

/-- The phase gate on a qubit has a measurement-free gadget. -/
theorem phaseL_mem_mfDom {bit : W → Bool} {q : W} (hq : bit q = false) :
    phaseL q ∈ mfDom bit :=
  ⟨⟨fun _ hw => absurd hw (by simp), hq⟩, fun _ _ e => nomatch e⟩

/-- **The locations of the injection have measurement-free gadgets**: only the preparation of
the magic state has none. -/
theorem mem_mfDom_of_mem_injL {bit : W → Bool} {q a c : W} (hq : bit q = false)
    (ha : bit a = false) (hc : bit c = true) (hqa : q ≠ a) {k : WLoc W}
    (hk : k ∈ injL q a c) : k ∈ mfDom bit := by
  simp only [injL, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨hc, fun _ _ e => nomatch e⟩
  · exact ⟨⟨hqa, hq, ha⟩, fun _ _ e => nomatch e⟩
  · exact ⟨⟨ha, hc⟩, fun _ _ e => nomatch e⟩
  · exact ⟨⟨fun w hw => by rw [Option.mem_toFinset.1 hw |> Option.some.inj |>.symm]; exact hc,
      hq⟩, fun _ _ e => nomatch e⟩

-- SKEL unit=g15.mp_inject size=M route=entries: a=m after CNOT, c=m, phase i^{m x_q}; R=|mm⟩⟨xx'|
/-- **Magic state injection without measurement is the gate `T`** (Gottesman, Sections 13.3,
15.3.1): for three different wires, every product of Kraus operators of the ideal channels of
the preparation of the magic state on `a` and of the locations of the injection (the reset of
`c`, the `CNOT` from `q` to `a`, the copy of `a` onto `c`, the phase gate on `q` controlled by
`c`) is the gate `T` on `q` times an operator on the wires `a` and `c`. -/
theorem exists_injT_eq {q a c : W} (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c)
    (s₀ : (prepT a).fam.idx) (s₁ : (WLoc.reset c).fam.idx) (s₂ : (WLoc.cnot q a).fam.idx)
    (s₃ : (WLoc.copy a c).fam.idx) (s₄ : (WLoc.cphase (some c) q 1).fam.idx) :
    ∃ R : Matrix (W → F2) (W → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : W => F2) R {a, c} ∧
        (WLoc.cphase (some c) q 1).fam.op s₄ * (WLoc.copy a c).fam.op s₃ *
            (WLoc.cnot q a).fam.op s₂ * (WLoc.reset c).fam.op s₁ * (prepT a).fam.op s₀ =
          on1 q tM * R := by
  sorry

/-- A trace-preserving family applied after `M`: `∑ (K M)† (K M) = M† M`. -/
theorem sum_conjTranspose_op_mul_mul {X : Type} [Fintype X] [DecidableEq X] {F : KFam X}
    (hF : F.IsTP) (M : Matrix X X ℂ) : ∑ s, (F.op s * M)ᴴ * (F.op s * M) = Mᴴ * M := by
  calc ∑ s, (F.op s * M)ᴴ * (F.op s * M) = ∑ s, Mᴴ * ((F.op s)ᴴ * F.op s) * M :=
        Finset.sum_congr rfl fun s _ => by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Mᴴ * M := by rw [← Finset.sum_mul, ← Finset.mul_sum, hF, Matrix.mul_one]

/-- **The injection reads both outcomes**: for three different wires, the products of Kraus
operators of the preparation of the magic state and of the locations of the injection form a
trace-preserving family, so that with `exists_injT_eq` the injection is the channel of the
gate `T` on `q` tensored with a channel on `a` and `c`. -/
theorem sum_injT_gram {q a c : W} (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c) :
    ∑ s₀ : (prepT a).fam.idx, ∑ s₁ : (WLoc.reset c).fam.idx,
      ∑ s₂ : (WLoc.cnot q a).fam.idx, ∑ s₃ : (WLoc.copy a c).fam.idx,
      ∑ s₄ : (WLoc.cphase (some c) q 1).fam.idx,
        ((WLoc.cphase (some c) q 1).fam.op s₄ * (WLoc.copy a c).fam.op s₃ *
            (WLoc.cnot q a).fam.op s₂ * (WLoc.reset c).fam.op s₁ * (prepT a).fam.op s₀)ᴴ *
          ((WLoc.cphase (some c) q 1).fam.op s₄ * (WLoc.copy a c).fam.op s₃ *
            (WLoc.cnot q a).fam.op s₂ * (WLoc.reset c).fam.op s₁ * (prepT a).fam.op s₀) = 1 := by
  let bit : W → Bool := fun w => decide (w = c)
  have hq : bit q = false := decide_eq_false hqc
  have ha : bit a = false := decide_eq_false hac
  have hc : bit c = true := decide_eq_true rfl
  have h0 := (WLoc.isProj_fam (prepT_ok (bit := bit) ha)).tp
  have h1 := (WLoc.isProj_fam (k := WLoc.reset c) hc).tp
  have h2 := (WLoc.isProj_fam (k := WLoc.cnot q a) ⟨hqa, hq, ha⟩).tp
  have h3 := (WLoc.isProj_fam (k := WLoc.copy a c) ⟨ha, hc⟩).tp
  have h4 := (WLoc.isProj_fam (k := WLoc.cphase (some c) q 1) (bit := bit)
    ⟨fun w hw => by rw [Option.mem_toFinset.1 hw |> Option.some.inj |>.symm]; exact hc, hq⟩).tp
  simp only [Matrix.mul_assoc, sum_conjTranspose_op_mul_mul h4, sum_conjTranspose_op_mul_mul h3,
    sum_conjTranspose_op_mul_mul h2, sum_conjTranspose_op_mul_mul h1]
  exact h0

end MFGad

end HilbertMB
