/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.Floor

/-!
# Hadamard-free `{CNOT, X, T}` circuits with clean ancillas

The circuit model of Mazumder, arXiv:2610.01024v3, Section 1 and Appendix A: circuits on the
wires `W` built from `CNOT`, `X` and the phase gates `T^k = diag(1, ω^k)`, `k ∈ ℤ/8`,
`ω = e^{2πi/8}` (so `S = T²`, `Z = T⁴`, `T† = T⁷`). No Hadamard, no measurement, no
feedforward, no catalyst; the circuit is exact. Such a circuit maps every computational basis
state to a computational basis state times a power of `ω`, so its action is recorded exactly
by `BState` (the bits on the wires and the exponent of `ω`).

The `T`-count of a circuit is the number of phase gates `T^k` with `k` odd: those with `k` even
are Clifford.

A circuit on the wires `D ⊕ A` *implements the diagonal gate with phase function `φ` on the data
qubits `D` with clean ancillas `A`* if, for every data basis state `x`, it maps `|x⟩|0⟩` to
`ω^{φ x + c} |x⟩|0⟩` for one global phase `c` independent of `x`. Since the gates are unitary,
this determines the action on `span{|x⟩|0⟩}` and says that the circuit equals
`U_φ ⊗ 1` there, up to a global phase.

Main results:

* `TCount.Circuit.implements_terms`: the phase of such a circuit is a phase polynomial whose
  number of odd terms is the `T`-count (the parities are affine because the ancillas start
  in `|0⟩`).
* `TCount.Circuit.tCount_ge_of_pureCubic`: the isotropy floor `t ≥ 2|D| + 1` for pure-cubic
  gates with a non-degenerate cubic form (arXiv:2610.01024v3, Corollary 16 with `d = 0`,
  including the clean-ancilla extension Corollary 18).
-/

namespace TCount

open Finset

/-- The gates of a Hadamard-free circuit on the wires `W`. `phase k i` is `T^k` on wire `i`. -/
inductive Gate (W : Type*) where
  | cnot (c t : W) (h : c ≠ t)
  | x (i : W)
  | phase (k : ZMod 8) (i : W)

/-- A computational basis state times `ω ^ phase`. -/
@[ext]
structure BState (W : Type*) where
  /-- bit on each wire -/
  bits : W → ZMod 2
  /-- exponent of `ω = e^{2πi/8}` -/
  phase : ZMod 8

namespace Gate

variable {W : Type*} [DecidableEq W]

/-- Action of a gate on a basis state. -/
def apply : Gate W → BState W → BState W
  | cnot c t _, s => ⟨Function.update s.bits t (s.bits t + s.bits c), s.phase⟩
  | x i, s => ⟨Function.update s.bits i (s.bits i + 1), s.phase⟩
  | phase k i, s => ⟨s.bits, s.phase + k * bitZ8 (s.bits i)⟩

/-- A gate costs one `T` gate when it is `T^k` with `k` odd. -/
def isT : Gate W → Bool
  | phase k _ => decide (odd8 k = 1)
  | _ => false

end Gate

namespace Circuit

variable {W : Type*} [DecidableEq W]

/-- Run a circuit (a list of gates, applied left to right) on a basis state. -/
def run : List (Gate W) → BState W → BState W
  | [], s => s
  | g :: C, s => run C (g.apply s)

/-- The `T`-count: the number of gates `T^k` with `k` odd. -/
def tCount (C : List (Gate W)) : ℕ := C.countP Gate.isT

@[simp] lemma run_nil (s : BState W) : run [] s = s := rfl
@[simp] lemma run_cons (g : Gate W) (C : List (Gate W)) (s : BState W) :
    run (g :: C) s = run C (g.apply s) := rfl

lemma run_append (C C' : List (Gate W)) (s : BState W) :
    run (C ++ C') s = run C' (run C s) := by
  induction C generalizing s with
  | nil => rfl
  | cons g C ih => exact ih _

omit [DecidableEq W] in
lemma tCount_append (C C' : List (Gate W)) : tCount (C ++ C') = tCount C + tCount C' := by
  simp [tCount, List.countP_append]

/-- The basis state `|x⟩|0⟩` on data `D` and ancillas `A`. -/
def clean {D A : Type*} (x : D → ZMod 2) (p : ZMod 8) : BState (D ⊕ A) :=
  ⟨Sum.elim x 0, p⟩

/-- `C` implements the diagonal gate with phase function `φ` on the data qubits `D`, with clean
ancillas `A`, exactly and up to a global phase. -/
def Implements {D A : Type*} [DecidableEq D] [DecidableEq A] (C : List (Gate (D ⊕ A)))
    (φ : (D → ZMod 2) → ZMod 8) : Prop :=
  ∃ c : ZMod 8, ∀ x, run C (clean x 0) = clean x (φ x + c)

/-! ### Symbolic execution on affine wires -/

section Symbolic

variable {D : Type*} [Fintype D]

/-- Symbolic action of a gate on wires holding affine forms in the data `x`; returns the new
wires and the phase terms emitted. -/
def symGate : Gate W → (W → Aff D) → (W → Aff D) × List (Term D)
  | .cnot c t _, ws => (Function.update ws t (ws t + ws c), [])
  | .x i, ws => (Function.update ws i (ws i + Aff.one), [])
  | .phase k i, ws => (ws, [⟨k, ws i⟩])

/-- Symbolic execution of a circuit. -/
def symRun : List (Gate W) → (W → Aff D) → (W → Aff D) × List (Term D)
  | [], ws => (ws, [])
  | g :: C, ws => ((symRun C (symGate g ws).1).1, (symGate g ws).2 ++ (symRun C (symGate g ws).1).2)

omit [Fintype D] in
lemma oddCount_symGate (g : Gate W) (ws : W → Aff D) :
    oddCount (symGate g ws).2 = if g.isT then 1 else 0 := by
  cases g with
  | cnot c t h => rfl
  | x i => rfl
  | phase k i =>
    simp only [symGate, oddCount, Gate.isT]
    by_cases h : odd8 k = 1 <;> simp [h]

omit [Fintype D] in
lemma oddCount_symRun (C : List (Gate W)) (ws : W → Aff D) :
    oddCount (symRun C ws).2 = tCount C := by
  induction C generalizing ws with
  | nil => rfl
  | cons g C ih =>
    simp only [symRun, oddCount, List.countP_append] at ih ⊢
    rw [ih, ← oddCount, oddCount_symGate]
    simp only [tCount, List.countP_cons]
    split <;> simp_all [Nat.add_comm]

lemma apply_eval (g : Gate W) (ws : W → Aff D) (x : D → ZMod 2) (p : ZMod 8) :
    g.apply ⟨fun w => (ws w).eval x, p⟩ =
      ⟨fun w => ((symGate g ws).1 w).eval x, p + evalTerms (symGate g ws).2 x⟩ := by
  cases g with
  | cnot c t h =>
    simp only [Gate.apply, symGate, evalTerms_nil, add_zero, BState.mk.injEq, and_true]
    funext w; by_cases hw : w = t
    · subst hw; simp
    · simp [Function.update_of_ne hw]
  | x i =>
    simp only [Gate.apply, symGate, evalTerms_nil, add_zero, BState.mk.injEq, and_true]
    funext w; by_cases hw : w = i
    · subst hw; simp
    · simp [Function.update_of_ne hw]
  | phase k i => simp [Gate.apply, symGate, Term.eval]

lemma run_eval (C : List (Gate W)) (ws : W → Aff D) (x : D → ZMod 2) (p : ZMod 8) :
    run C ⟨fun w => (ws w).eval x, p⟩ =
      ⟨fun w => ((symRun C ws).1 w).eval x, p + evalTerms (symRun C ws).2 x⟩ := by
  induction C generalizing ws p with
  | nil => simp [symRun]
  | cons g C ih =>
    rw [run_cons, apply_eval, ih]
    simp [symRun, add_assoc]

end Symbolic

/-- The initial wires: data wire `d` holds `x d`, ancillas hold `0`. -/
def initWires {D A : Type*} [DecidableEq D] : D ⊕ A → Aff D :=
  Sum.elim Aff.var fun _ => 0

/-- **Phase polynomial of a Hadamard-free circuit with clean ancillas**
(arXiv:2610.01024v3, Section 2.1 and Corollary 18): if `C` implements `φ`, then
`φ x + c = ∑ⱼ kⱼ [ℓⱼ(x)]` for affine forms `ℓⱼ` in the data bits, with exactly `tCount C` odd
coefficients. -/
theorem implements_terms {D A : Type*} [Fintype D] [DecidableEq D] [DecidableEq A]
    {C : List (Gate (D ⊕ A))} {φ : (D → ZMod 2) → ZMod 8} (h : Implements C φ) :
    ∃ (L : List (Term D)) (c : ZMod 8), oddCount L = tCount C ∧
      ∀ x, evalTerms L x = φ x + c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(symRun C (initWires (A := A))).2, c, oddCount_symRun _ _, fun x => ?_⟩
  have h0 : (clean x 0 : BState (D ⊕ A)) =
      ⟨fun w => ((initWires (A := A)) w).eval x, 0⟩ := by
    ext w
    · cases w <;> simp [clean, initWires]
    · rfl
  have := congrArg BState.phase (hc x)
  rw [h0, run_eval] at this
  simpa [clean] using this

/-- **The isotropy floor for Hadamard-free circuits** (arXiv:2610.01024v3, Corollary 16 with
`d = 0` and Corollary 18). Every Hadamard-free `{CNOT, X, T}` circuit with clean ancillas that
implements a pure-cubic diagonal gate with non-degenerate cubic form on `n ≥ 1` qubits has
`T`-count at least `2n + 1`. -/
theorem tCount_ge_of_pureCubic {D A : Type*} [Fintype D] [DecidableEq D] [DecidableEq A]
    [Nonempty D] {C : List (Gate (D ⊕ A))} {φ : (D → ZMod 2) → ZMod 8}
    {T : D → D → D → ZMod 2} (h : Implements C φ) (hφ : IsPureCubic φ T)
    (hT : Nondegenerate T) : 2 * Fintype.card D + 1 ≤ tCount C := by
  obtain ⟨L, c, hcount, hL⟩ := implements_terms h
  rw [← hcount]
  exact oddCount_ge_of_pureCubic hL hφ hT

end Circuit

end TCount
