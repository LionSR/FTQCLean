/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.MBQCCluster

/-!
# Composing measurement patterns on one cluster state

Gottesman's Chapter 20 (titled only in the 2026 draft). The files `FTQCLean.Stabilizer.MBQC` and
`FTQCLean.Stabilizer.MBQCCluster` treat single patterns: a chain of measurements of a
one-dimensional cluster state, and the four-qubit `CNOT` pattern. Here patterns are composed.

**On a chain.** Measuring the cluster state of length `|θs₁| + |θs₂|` with the adaptive pattern
for `θs₁ ++ θs₂` is measuring the first pattern and then the second one, whose angles are adapted
to the byproduct propagated out of the first (`MBQC.adaptiveAngles_append`,
`MBQC.byproduct_append`); it implements the composed unitary `U₂ U₁` up to the final propagated
byproduct (`MBQC.measChain_cluster_compose`).

**On a register.** A pattern is a list of commands `E a b` (controlled-`Z`) and `M i θ s`
(measurement with fixed outcome, as a projector) on a register (`MBQC.Cmd`, `MBQC.runPattern`).
Commands on disjoint qubits commute (`MBQC.Cmd.run_comm`), so running a pattern `E₁ M₁` and then
`E₂ M₂` is running `E₁ E₂ M₁ M₂`: preparing one cluster state for both patterns first and
measuring afterwards, provided the second pattern does not entangle the qubits measured by the
first (`MBQC.runPattern_compose`). The entangling stage multiplies by the controlled-`Z` phases of
all the edges, in any order (`MBQC.runPattern_entangle`).

**The `CNOT` pattern.** The matrix `MBQC.cnot` of the pattern is the library's
`Clifford.cnot 0 1` on the two-qubit register (`MBQC.cnot_submatrix_pairEquiv`), and the pattern
implements `Clifford.cnot 0 1` up to its Pauli byproduct (`MBQC.cnotPattern_eq_clifford`); this
is the identification used by `MBQC.mbqcGates`.

## What is not proved

The evaluation of two-dimensional composite patterns beyond the identification of their
structure (the semantics of each standard pattern on a general register is only proved for the
chain and the four-qubit `CNOT` pattern), and the fault tolerance of measurement-based
computation (Raussendorf–Harrington–Goyal).

## References

* R. Raussendorf, D. E. Browne, H. J. Briegel, *Measurement-based quantum computation on cluster
  states*, Phys. Rev. A 68, 022312 (2003).
* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, J. ACM 54 (2007).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Chapter 20 (draft of
  2026).
-/

open Matrix Complex
open scoped Kronecker

namespace MBQC

/-! ### Composing patterns on one chain -/

section Chain

theorem teleChain_append : ∀ (l₁ l₂ : List (ℝ × Bool)) (ψ : Fin 2 → ℂ),
    teleChain (l₁ ++ l₂) ψ = teleChain l₂ (teleChain l₁ ψ)
  | [], _, _ => rfl
  | (θ, s) :: l₁, l₂, ψ => by
    rw [List.cons_append, teleChain, teleChain, teleChain_append l₁ l₂]

theorem chainOp_append : ∀ l₁ l₂ : List (ℝ × Bool),
    chainOp (l₁ ++ l₂) = chainOp l₂ * chainOp l₁
  | [], l₂ => by simp [chainOp]
  | (θ, s) :: l₁, l₂ => by
    rw [List.cons_append, chainOp, chainOp, chainOp_append l₁ l₂, Matrix.mul_assoc]

theorem idealOp_append : ∀ θs₁ θs₂ : List ℝ,
    idealOp (θs₁ ++ θs₂) = idealOp θs₂ * idealOp θs₁
  | [], θs₂ => by simp [idealOp]
  | θ :: θs₁, θs₂ => by
    rw [List.cons_append, idealOp, idealOp, idealOp_append θs₁ θs₂, Matrix.mul_assoc]

theorem byproduct_append : ∀ (ss₁ ss₂ : List Bool) (ab : Bool × Bool),
    byproduct (ss₁ ++ ss₂) ab = byproduct ss₂ (byproduct ss₁ ab)
  | [], _, _ => rfl
  | s :: ss₁, ss₂, (a, b) => by
    rw [List.cons_append, byproduct, byproduct, byproduct_append ss₁ ss₂]

/-- **The angles of a composed pattern**: the second pattern is measured at the angles adapted to
the byproduct left by the first. -/
theorem adaptiveAngles_append : ∀ (θs₁ : List ℝ) (ss₁ : List Bool), θs₁.length = ss₁.length →
    ∀ (θs₂ : List ℝ) (ss₂ : List Bool) (ab : Bool × Bool),
      adaptiveAngles (θs₁ ++ θs₂) (ss₁ ++ ss₂) ab =
        adaptiveAngles θs₁ ss₁ ab ++ adaptiveAngles θs₂ ss₂ (byproduct ss₁ ab)
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | θ :: θs₁, s :: ss₁, h, θs₂, ss₂, (a, b) => by
    simp only [List.cons_append, adaptiveAngles, byproduct]
    rw [adaptiveAngles_append θs₁ ss₁ (by simpa using h)]

theorem length_adaptiveAngles : ∀ (θs : List ℝ) (ss : List Bool), θs.length = ss.length →
    ∀ ab, (adaptiveAngles θs ss ab).length = θs.length
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | θ :: θs, s :: ss, h, (a, b) => by
    simp only [adaptiveAngles, List.length_cons]
    rw [length_adaptiveAngles θs ss (by simpa using h)]

/-- **Composition of two patterns on one chain** (Raussendorf–Browne–Briegel; Danos–Kashefi–
Panangaden). Let the first pattern carry the angles `θs₁` with outcomes `ss₁`, and the second the
angles `θs₂` with outcomes `ss₂`. Measuring the full cluster state of length `|θs₁| + |θs₂|` at
the adaptive angles of the concatenation is the same as measuring the first pattern and then the
second pattern, whose angles are adapted to the byproduct `byproduct ss₁` propagated out of the
first one; and it implements the composed computation `U₂ U₁ = idealOp θs₂ * idealOp θs₁` up to
the final propagated byproduct `byproduct ss₂ (byproduct ss₁)`, a phase and the normalization. -/
theorem measChain_cluster_compose (θs₁ θs₂ : List ℝ) (ss₁ ss₂ : List Bool)
    (h₁ : θs₁.length = ss₁.length) (h₂ : θs₂.length = ss₂.length) (ψ : Fin 2 → ℂ) :
    measChain (adaptiveAngles (θs₁ ++ θs₂) (ss₁ ++ ss₂) (false, false))
        (cluster (adaptiveAngles (θs₁ ++ θs₂) (ss₁ ++ ss₂) (false, false)).length ψ) =
      teleChain (adaptiveAngles θs₂ ss₂ (byproduct ss₁ (false, false)))
        (measChain (adaptiveAngles θs₁ ss₁ (false, false))
          (cluster (adaptiveAngles θs₁ ss₁ (false, false)).length ψ)) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧
      measChain (adaptiveAngles (θs₁ ++ θs₂) (ss₁ ++ ss₂) (false, false))
          (cluster (adaptiveAngles (θs₁ ++ θs₂) (ss₁ ++ ss₂) (false, false)).length ψ) =
        (s2 ^ (θs₁.length + θs₂.length) * c) •
          ((xPow (byproduct ss₂ (byproduct ss₁ (false, false))).1 *
            zPow (byproduct ss₂ (byproduct ss₁ (false, false))).2) *ᵥ
              ((idealOp θs₂ * idealOp θs₁) *ᵥ ψ)) := by
  have h : (θs₁ ++ θs₂).length = (ss₁ ++ ss₂).length := by simp [h₁, h₂]
  refine ⟨?_, ?_⟩
  · rw [measChain_cluster, measChain_cluster, adaptiveAngles_append θs₁ ss₁ h₁,
      teleChain_append]
  · obtain ⟨c, hc, hop⟩ := measChain_cluster_adaptive (θs₁ ++ θs₂) (ss₁ ++ ss₂) h ψ
    refine ⟨c, hc, ?_⟩
    rw [hop, byproduct_append, idealOp_append, List.length_append]

end Chain

/-! ### Patterns on a register: entangle first, measure afterwards -/

section Register

variable {ι : Type*} [DecidableEq ι]

/-- A state of a register of qubits `ι`, as its amplitudes. -/
abbrev RegState (ι : Type*) := (ι → Fin 2) → ℂ

/-- The controlled-`Z` gate on the qubits `a`, `b` of a register. -/
def entangle (a b : ι) (Ψ : RegState ι) : RegState ι :=
  fun x ↦ czSign (x a) (x b) * Ψ x

/-- The measurement of the qubit `i` in the basis `measVec θ` with outcome `s`, as the projector
`|m⟩⟨m|` on that qubit (the unnormalized post-measurement state; the measured qubit stays in the
register, in the state `|m⟩`). -/
noncomputable def measureAt [Fintype ι] (i : ι) (θ : ℝ) (s : Bool) (Ψ : RegState ι) :
    RegState ι :=
  fun x ↦ measVec θ s (x i) * ∑ a, measCovec θ s a * Ψ (Function.update x i a)

/-- The commands of a measurement pattern (with the outcomes fixed): `E a b` entangles the qubits
`a`, `b` by a controlled-`Z` gate, `M i θ s` measures the qubit `i` at the angle `θ` with outcome
`s`. Pauli corrections are not commands: they are tracked as byproducts. -/
inductive Cmd (ι : Type*)
  | E (a b : ι)
  | M (i : ι) (θ : ℝ) (s : Bool)

/-- The action of a command. -/
noncomputable def Cmd.run [Fintype ι] : Cmd ι → RegState ι → RegState ι
  | .E a b => entangle a b
  | .M i θ s => measureAt i θ s

/-- Two commands act on disjoint qubits (any two entangling commands count as disjoint, since
controlled-`Z` gates commute). -/
def Cmd.Disjoint : Cmd ι → Cmd ι → Prop
  | .E _ _, .E _ _ => True
  | .E a b, .M i _ _ => i ≠ a ∧ i ≠ b
  | .M i _ _, .E a b => i ≠ a ∧ i ≠ b
  | .M i _ _, .M j _ _ => i ≠ j

/-- Running a pattern: the commands of the list are applied in order, the head first. -/
noncomputable def runPattern [Fintype ι] : List (Cmd ι) → RegState ι → RegState ι
  | [], Ψ => Ψ
  | c :: l, Ψ => runPattern l (c.run Ψ)

variable [Fintype ι]

theorem runPattern_append : ∀ (l₁ l₂ : List (Cmd ι)) (Ψ : RegState ι),
    runPattern (l₁ ++ l₂) Ψ = runPattern l₂ (runPattern l₁ Ψ)
  | [], _, _ => rfl
  | c :: l₁, l₂, Ψ => by
    rw [List.cons_append, runPattern, runPattern, runPattern_append l₁ l₂]

omit [DecidableEq ι] [Fintype ι] in
theorem entangle_comm (a b a' b' : ι) (Ψ : RegState ι) :
    entangle a b (entangle a' b' Ψ) = entangle a' b' (entangle a b Ψ) := by
  funext x
  simp only [entangle]
  ring

theorem entangle_measureAt {a b i : ι} (ha : i ≠ a) (hb : i ≠ b) (θ : ℝ) (s : Bool)
    (Ψ : RegState ι) : entangle a b (measureAt i θ s Ψ) = measureAt i θ s (entangle a b Ψ) := by
  funext x
  simp only [entangle, measureAt, Function.update_of_ne (Ne.symm ha),
    Function.update_of_ne (Ne.symm hb), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

theorem measureAt_comm {i j : ι} (hij : i ≠ j) (θ θ' : ℝ) (s s' : Bool) (Ψ : RegState ι) :
    measureAt i θ s (measureAt j θ' s' Ψ) = measureAt j θ' s' (measureAt i θ s Ψ) := by
  funext x
  simp only [measureAt, Function.update_of_ne hij,
    Function.update_of_ne (Ne.symm hij), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Function.update_comm hij]
  ring

/-- **Commands on disjoint qubits commute.** -/
theorem Cmd.run_comm {c d : Cmd ι} (h : c.Disjoint d) (Ψ : RegState ι) :
    c.run (d.run Ψ) = d.run (c.run Ψ) := by
  cases c with
  | E a b =>
    cases d with
    | E a' b' => exact entangle_comm a b a' b' Ψ
    | M i θ s => exact entangle_measureAt h.1 h.2 θ s Ψ
  | M i θ s =>
    cases d with
    | E a b => exact (entangle_measureAt h.1 h.2 θ s Ψ).symm
    | M j θ' s' => exact measureAt_comm h θ θ' s s' Ψ

theorem runPattern_cons_comm {c : Cmd ι} : ∀ {l : List (Cmd ι)}, (∀ d ∈ l, c.Disjoint d) →
    ∀ Ψ : RegState ι, runPattern l (c.run Ψ) = c.run (runPattern l Ψ)
  | [], _, _ => rfl
  | d :: l, h, Ψ => by
    rw [runPattern, runPattern, ← Cmd.run_comm (h d (by simp)),
      runPattern_cons_comm (fun e he ↦ h e (by simp [he]))]

/-- **Exchanging two blocks of commands on disjoint qubits.** -/
theorem runPattern_append_comm : ∀ {l₁ l₂ : List (Cmd ι)},
    (∀ c ∈ l₁, ∀ d ∈ l₂, c.Disjoint d) →
    ∀ Ψ : RegState ι, runPattern (l₁ ++ l₂) Ψ = runPattern (l₂ ++ l₁) Ψ
  | [], l₂, _, Ψ => by simp
  | c :: l₁, l₂, h, Ψ => by
    rw [List.cons_append, runPattern, runPattern_append_comm (fun c' hc' d hd ↦
      h c' (by simp [hc']) d hd), runPattern_append, runPattern_append,
      runPattern_cons_comm (h c (by simp)), runPattern]

/-- **Composition of patterns on one cluster state** (the standardization of Danos–Kashefi–
Panangaden for composition). Running the pattern `E₁ M₁` (entangle, then measure) and then the
pattern `E₂ M₂` gives the same state as preparing the whole cluster state `E₁ E₂` first and
measuring afterwards, `M₁` then `M₂`, provided the second pattern does not entangle the qubits
measured by the first. -/
theorem runPattern_compose {E₁ M₁ E₂ M₂ : List (Cmd ι)}
    (h : ∀ c ∈ M₁, ∀ d ∈ E₂, c.Disjoint d) (Ψ : RegState ι) :
    runPattern (E₂ ++ M₂) (runPattern (E₁ ++ M₁) Ψ) =
      runPattern ((E₁ ++ E₂) ++ (M₁ ++ M₂)) Ψ := by
  rw [← runPattern_append, List.append_assoc, List.append_assoc, ← List.append_assoc M₁,
    runPattern_append E₁, runPattern_append (M₁ ++ E₂), runPattern_append_comm h,
    ← runPattern_append, ← runPattern_append E₁, List.append_assoc E₂]

/-- The entangling stage of a pattern multiplies the amplitudes by the controlled-`Z` phases of
all its edges, in any order: applied to `|+⟩^{⊗ ι}`, it prepares the graph state of the edges. -/
theorem runPattern_entangle (l : List (ι × ι)) (Ψ : RegState ι) (x : ι → Fin 2) :
    runPattern (l.map fun e ↦ Cmd.E e.1 e.2) Ψ x =
      (l.map fun e ↦ czSign (x e.1) (x e.2)).prod * Ψ x := by
  induction l generalizing Ψ with
  | nil => simp [runPattern]
  | cons e l ih =>
    simp only [List.map_cons, runPattern, Cmd.run, ih, entangle, List.prod_cons]
    ring

end Register

/-! ### The controlled-NOT pattern and the library's `CNOT` -/

section CNOT

/-- The two-qubit register `Fin 2 → F2` as pairs of bits. -/
def pairEquiv : (Fin 2 → F2) ≃ Fin 2 × Fin 2 where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem cnot_iff (x y : Fin 2 → F2) :
    (x = Function.update y 1 (y 1 + y 0)) ↔ ((pairEquiv y).1 = (pairEquiv x).1 ∧
      (pairEquiv y).2 = (pairEquiv x).2 + (pairEquiv x).1) := by
  revert x y
  decide

/-- **The pattern `CNOT` is the library's `CNOT`**: the matrix `MBQC.cnot` on pairs of bits is
`Clifford.cnot 0 1` on the two-qubit register. -/
theorem cnot_submatrix_pairEquiv :
    MBQC.cnot.submatrix pairEquiv pairEquiv = Clifford.cnot (0 : Fin 2) 1 := by
  ext x y
  simp only [submatrix_apply, MBQC.cnot, Clifford.cnot, Matrix.of_apply]
  exact if_congr (cnot_iff x y).symm rfl rfl

/-- **The four-qubit pattern implements `Clifford.cnot` on the register** (Raussendorf–Browne–
Briegel): for every two-qubit register state `Ψ`, measuring the pattern with outcomes `s₁`, `s₂`
leaves `Clifford.cnot 0 1 Ψ`, up to the Pauli byproduct `Z^{s₁} ⊗ Z^{s₁} X^{s₂}` (reindexed to
the register), the sign `(-1)^{s₁ s₂}` and the amplitude `1/2`. -/
theorem cnotPattern_eq_clifford (s₁ s₂ : Bool) (Ψ : (Fin 2 → F2) → ℂ) :
    cnotPattern s₁ s₂ (Ψ ∘ pairEquiv.symm) ∘ pairEquiv =
      ((1 / 2 : ℂ) * sgn (s₁ && s₂)) •
        (((zPow s₁ ⊗ₖ (zPow s₁ * xPow s₂)).submatrix pairEquiv pairEquiv) *ᵥ
          (Clifford.cnot (0 : Fin 2) 1 *ᵥ Ψ)) := by
  rw [cnotPattern_eq, ← cnot_submatrix_pairEquiv]
  have hΨ : Ψ = (Ψ ∘ pairEquiv.symm) ∘ pairEquiv := by
    funext x
    simp
  conv_rhs => rw [hΨ]
  rw [submatrix_mulVec_equiv, submatrix_mulVec_equiv]
  rfl

end CNOT

end MBQC
