/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GraphState
import FTQCLean.Stabilizer.MBQC
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.LinearAlgebra.Matrix.Kronecker
import FTQCLean.FT.Universality

/-!
# Measurement-based computation on the full cluster state, and a controlled-NOT pattern

Gottesman's Chapter 20 ("Graph states", only titled in the 2026 draft). The file
`FTQCLean.Stabilizer.MBQC` treats the one-dimensional cluster state one bit teleportation at a
time: entangle the input with a fresh `|+⟩`, measure, repeat (`MBQC.teleChain`). Here the whole
cluster state is prepared first and measured afterwards, as in the one-way quantum computer.

**The full one-dimensional cluster state.** The state `MBQC.cluster n ψ` on `n + 1` qubits is the
product state `ψ ⊗ |+⟩^{⊗ n}` followed by a controlled-`Z` gate on every pair of neighbouring
qubits; for the input `|+⟩` it is the graph state of the path on `n + 1` vertices
(`MBQC.cluster_plus_eq_graphState`). Measuring its first `n` qubits one after the other in the
bases `measVec θ_i`, with outcomes `s_i` (`MBQC.measChain`), leaves on the last qubit exactly the
state produced by the chain of one-bit teleportations (`MBQC.measChain_cluster`): the
controlled-`Z` gates acting on later qubits commute with the measurements of earlier ones. With
`MBQC.teleChain_eq` and `MBQC.teleChain_adaptive`, measuring the full cluster state at adapted
angles implements `H R_z(θ_n) ⋯ H R_z(θ_1)` up to a known Pauli operator
(`MBQC.measChain_cluster_adaptive`).

**A controlled-NOT pattern.** On the four qubits `c` (control), `t` (target input), `m`, `o`
(target output), with the input `ψ` on `c, t`, fresh `|+⟩` on `m, o` and controlled-`Z` gates on
the edges `t – m`, `m – o`, `c – m` (a T-shaped piece of the two-dimensional square-lattice cluster
state), measuring `t` and `m` in the `X` basis with outcomes `s₁`, `s₂` leaves on `c, o` the state
`(1/2) (-1)^{s₁ s₂} (Z^{s₁} ⊗ Z^{s₁} X^{s₂}) CNOT ψ` (`MBQC.cnotPattern_eq`): the target is
teleported through `H`, the controlled-`Z`, and `H` again, and `H CZ H = CNOT`. Each outcome pair
has probability `1/4`, independently of the input (`MBQC.normSq4_cnotPattern`).

**Universality.** The gates implemented by measurement patterns (`MBQC.mbqcGates`: global phases,
the gate `H R_z(θ)` of one measured qubit of a one-dimensional cluster on any qubit, and the
controlled-NOT of the four-qubit pattern on any pair of qubits) generate the whole unitary group
of every finite register (`MBQC.unitary_mem_closure_mbqcGates`). The single-qubit gates give
`H`, every `R_z(θ)`, hence `R_x(β) = H R_z(β) H` (`MBQC.hadamard_rot_hadamard` in the library's
conventions), and so all of `U(2)` by the Euler decomposition
(`Universality.su2Euler_of_orthogonal`); with `CNOT` this is universal by
`Universality.unitary_mem_cnotSinglePhase_of_sitesAndPairs` in `FTQCLean.FT.Universality`.

Sources: R. Raussendorf and H. J. Briegel, *A one-way quantum computer*, Phys. Rev. Lett. 86,
5188 (2001); R. Raussendorf, D. E. Browne and H. J. Briegel, *Measurement-based quantum
computation on cluster states*, Phys. Rev. A 68, 022312 (2003), Sections II–III; V. Danos,
E. Kashefi and P. Panangaden, *The measurement calculus*, J. ACM 54 (2007), Section 2 (the
four-qubit `CNOT` pattern `X₄^{s₃} Z₄^{s₂} Z₁^{s₂} M₃^0 M₂^0 E₁₃ E₂₃ E₃₄`); M. A. Nielsen,
*Cluster-state quantum computation*, Rep. Math. Phys. 57, 147 (2006); D. Gottesman, *Surviving as
a Quantum Computer in a Classical World* (2026 draft), Chapter 20 (titled only) and Section 5.3.

## Main definitions

* `MBQC.czSign`, `MBQC.cluster`: the controlled-`Z` phase and the `(n + 1)`-qubit cluster state
  with input `ψ`.
* `MBQC.measChain`: measuring the first qubits of a state one after the other.
* `MBQC.cnotPatternState`, `MBQC.cnotPattern`, `MBQC.cnot`: the four-qubit `CNOT` pattern and the
  two-qubit `CNOT` matrix.
* `MBQC.toF2`, `MBQC.mbqcGates`: `Fin 2`-indexed gates as `F2`-indexed ones, and the gates
  implemented by measurement patterns on a register.

## Main statements

* `MBQC.cluster_succ_cons`: the cluster state on `n + 2` qubits, split at its first qubit.
* `MBQC.measChain_cluster`, `MBQC.measChain_cluster_eq`, `MBQC.measChain_cluster_adaptive`:
  measuring the full cluster state performs the chain of one-bit teleportations.
* `MBQC.cluster_plus_eq_graphState`: the cluster state with input `|+⟩` is the graph state of
  the path graph.
* `MBQC.cnotPattern_eq`, `MBQC.normSq4_cnotPattern`: the `CNOT` pattern.
* `MBQC.toF2_hadamard_mul_rz`: the gate of one measured qubit in the library's conventions.
* `MBQC.unitary_mem_closure_mbqcGates`: universality of measurement-based computation.
-/

open Matrix Complex
open scoped Kronecker

namespace MBQC

/-! ### The full one-dimensional cluster state -/

/-- The phase `(-1)^{a b}` of a controlled-`Z` gate on the basis state `|a b⟩`. -/
def czSign (a b : Fin 2) : ℂ := (-1) ^ (a.val * b.val)

theorem czSign_eq_ite (a b : Fin 2) : czSign a b = if a = 1 ∧ b = 1 then -1 else 1 := by
  fin_cases a <;> fin_cases b <;> simp [czSign]

/-- The one-dimensional cluster state on the qubits `0, …, n`, with input `ψ` on qubit `0`: the
product state `ψ ⊗ |+⟩^{⊗ n}` followed by a controlled-`Z` gate on every pair `i, i + 1`. -/
noncomputable def cluster (n : ℕ) (ψ : Fin 2 → ℂ) : (Fin (n + 1) → Fin 2) → ℂ := fun x =>
  (∏ i : Fin n, czSign (x i.castSucc) (x i.succ)) * (ψ (x 0) * ∏ i : Fin n, plus (x i.succ))

/-- The part of the cluster state on the qubits after the input. -/
private noncomputable def clusterRest (n : ℕ) (x : Fin (n + 1) → Fin 2) : ℂ :=
  (∏ i : Fin n, czSign (x i.castSucc) (x i.succ)) * ∏ i : Fin n, plus (x i.succ)

private theorem cluster_eq (n : ℕ) (ψ : Fin 2 → ℂ) (x : Fin (n + 1) → Fin 2) :
    cluster n ψ x = ψ (x 0) * clusterRest n x := by
  simp only [cluster, clusterRest]
  ring

/-- **The cluster state split at its first qubit**: the first qubit, in state `ψ`, is joined by a
controlled-`Z` gate to the second one, in state `|+⟩`, which carries the rest of the cluster. -/
theorem cluster_succ_cons (n : ℕ) (ψ : Fin 2 → ℂ) (a : Fin 2) (x : Fin (n + 1) → Fin 2) :
    cluster (n + 1) ψ (Fin.cons a x) =
      czSign a (x 0) * (ψ a * plus (x 0)) * clusterRest n x := by
  simp only [cluster, clusterRest, Fin.prod_univ_succ (n := n), Fin.cons_zero,
    Fin.castSucc_zero, Fin.cons_succ, ← Fin.succ_castSucc]
  ring

/-- Measuring the first qubits of a state, one after the other: the qubit `0` is measured in the
basis `measVec θ₁` with outcome `s₁` (the bra `⟨measVec θ₁ s₁|` is applied to it), then the next
qubit, and so on; the unnormalized state of the last qubit remains. -/
noncomputable def measChain : (l : List (ℝ × Bool)) → ((Fin (l.length + 1) → Fin 2) → ℂ) →
    Fin 2 → ℂ
  | [], Ψ => fun y => Ψ fun _ => y
  | (θ, s) :: l, Ψ => measChain l fun x => ∑ a, measCovec θ s a * Ψ (Fin.cons a x)

/-- **Measuring the full cluster state is the chain of one-bit teleportations** (Raussendorf and
Briegel 2001; Raussendorf, Browne and Briegel 2003, Section II): preparing the whole cluster
state with input `ψ` and then measuring its first qubits one after the other leaves the last qubit
in the state `teleChain l ψ` obtained by entangling and measuring one qubit at a time. -/
theorem measChain_cluster : ∀ (l : List (ℝ × Bool)) (ψ : Fin 2 → ℂ),
    measChain l (cluster l.length ψ) = teleChain l ψ
  | [], ψ => by
    funext y
    simp [measChain, cluster, teleChain]
  | (θ, s) :: l, ψ => by
    have hstep : (fun x : Fin (l.length + 1) → Fin 2 =>
        ∑ a, measCovec θ s a * cluster (l.length + 1) ψ (Fin.cons a x)) =
        cluster l.length (teleStep θ s ψ) := by
      funext x
      rw [cluster_eq, teleStep_apply]
      simp only [cluster_succ_cons, czSign_eq_ite, cz, prodState]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    change measChain l (fun x => ∑ a, measCovec θ s a * cluster (l.length + 1) ψ (Fin.cons a x))
      = _
    rw [hstep, measChain_cluster l, teleChain]

/-- Measuring the full cluster state implements `X^{s_n} H R_z(θ_n) ⋯ X^{s_1} H R_z(θ_1)` on the
input, with amplitude `2^{-n/2}`. -/
theorem measChain_cluster_eq (l : List (ℝ × Bool)) (ψ : Fin 2 → ℂ) :
    measChain l (cluster l.length ψ) = s2 ^ l.length • (chainOp l *ᵥ ψ) := by
  rw [measChain_cluster, teleChain_eq]

/-- **Measurement-based computation on the full cluster state** (Raussendorf and Briegel 2001):
measuring the first qubits of the cluster state at the adapted angles `adaptiveAngles θs ss`, with
any outcomes `ss`, implements `H R_z(θ_n) ⋯ H R_z(θ_1)` on the input, up to the Pauli byproduct
`X^a Z^b` known from the outcomes, a global phase and the normalization. -/
theorem measChain_cluster_adaptive (θs : List ℝ) (ss : List Bool) (h : θs.length = ss.length)
    (ψ : Fin 2 → ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ measChain (adaptiveAngles θs ss (false, false))
        (cluster (adaptiveAngles θs ss (false, false)).length ψ) =
      (s2 ^ θs.length * c) • ((xPow (byproduct ss (false, false)).1 *
        zPow (byproduct ss (false, false)).2) *ᵥ (idealOp θs *ᵥ ψ)) := by
  rw [measChain_cluster]
  exact teleChain_adaptive θs ss h ψ

/-! ### The cluster state is the graph state of a path -/

/-- The edges of the path graph on `n + 1` vertices are the pairs `{i, i + 1}`. -/
private theorem edgeFinset_pathGraph (n : ℕ) :
    (SimpleGraph.pathGraph (n + 1)).edgeFinset =
      Finset.univ.image fun i : Fin n => s(i.castSucc, i.succ) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
      Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
    constructor
    · rintro (h | h)
      · exact ⟨⟨u.val, by omega⟩,
          Or.inl ⟨Fin.ext rfl, Fin.ext (by simp only [Fin.val_succ]; omega)⟩⟩
      · exact ⟨⟨v.val, by omega⟩,
          Or.inr ⟨Fin.ext rfl, Fin.ext (by simp only [Fin.val_succ]; omega)⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · left; simp
      · right; simp

private theorem edgePhase_eq_czSign {n : ℕ} (x : Fin (n + 1) → F2) (i : Fin n) :
    StabCode.edgePhase x s(i.castSucc, i.succ) = czSign (x i.castSucc) (x i.succ) :=
  rfl

/-- The amplitudes of the cluster state with input `|+⟩`. -/
private theorem cluster_plus_apply (n : ℕ) (x : Fin (n + 1) → Fin 2) :
    cluster n plus x = s2 ^ (n + 1) * ∏ i : Fin n, czSign (x i.castSucc) (x i.succ) := by
  have hplus : ∀ a : Fin 2, plus a = s2 := fun a => by fin_cases a <;> rfl
  unfold cluster
  rw [hplus, Finset.prod_congr rfl fun i _ => hplus _, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_succ']
  ring

/-- The amplitudes of the graph state of the path. -/
private theorem graphState_pathGraph_apply (n : ℕ) (x : Fin (n + 1) → F2) :
    StabCode.graphState (SimpleGraph.pathGraph (n + 1)) x =
      s2 ^ (n + 1) * ∏ i : Fin n, czSign (x i.castSucc) (x i.succ) := by
  have hinj : Set.InjOn (fun i : Fin n => s(i.castSucc, i.succ))
      (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ hij
    rcases Sym2.eq_iff.1 hij with ⟨h, -⟩ | ⟨h₁, h₂⟩
    · exact Fin.castSucc_injective _ h
    · have e₁ := congrArg Fin.val h₁
      have e₂ := congrArg Fin.val h₂
      simp only [Fin.val_castSucc, Fin.val_succ] at e₁ e₂
      omega
  have hprod : ∏ e ∈ (SimpleGraph.pathGraph (n + 1)).edgeFinset, StabCode.edgePhase x e =
      ∏ i : Fin n, czSign (x i.castSucc) (x i.succ) := by
    rw [edgeFinset_pathGraph, Finset.prod_image hinj]
    rfl
  have hsqrt : √((2 : ℝ) ^ (n + 1)) = √2 ^ (n + 1) :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2
      (by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)])
  unfold StabCode.graphState
  rw [hprod, Fintype.card_fin, hsqrt, Complex.ofReal_pow, ← inv_pow]
  rfl

/-- **The cluster state with input `|+⟩` is the graph state of the path** on `n + 1` vertices
(Raussendorf and Briegel 2001; Gottesman, Section 5.3): the cluster states of measurement-based
computation are the graph states of `FTQCLean.Stabilizer.GraphState`. -/
theorem cluster_plus_eq_graphState (n : ℕ) (x : Fin (n + 1) → F2) :
    cluster n plus x = StabCode.graphState (SimpleGraph.pathGraph (n + 1)) x := by
  rw [graphState_pathGraph_apply]
  exact cluster_plus_apply n x

/-! ### A controlled-NOT pattern on a piece of the two-dimensional cluster state -/

/-- The four-qubit state of the `CNOT` pattern, as the amplitude of `|c t m o⟩`: the input `ψ` on
the control `c` and the target `t`, `|+⟩` on `m` and `o`, and controlled-`Z` gates on the edges
`t – m`, `m – o` and `c – m` (a T-shaped piece of the square-lattice cluster state). -/
noncomputable def cnotPatternState (ψ : Fin 2 × Fin 2 → ℂ) (c t m o : Fin 2) : ℂ :=
  czSign t m * czSign m o * czSign c m * (ψ (c, t) * plus m * plus o)

/-- The `CNOT` pattern: measuring the qubits `t` and `m` of `cnotPatternState ψ` in the `X` basis
(`measVec 0`) with outcomes `s₁` and `s₂`; the unnormalized state of `c` and `o` remains. -/
noncomputable def cnotPattern (s₁ s₂ : Bool) (ψ : Fin 2 × Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ :=
  fun p => ∑ t, ∑ m, measCovec 0 s₁ t * measCovec 0 s₂ m * cnotPatternState ψ p.1 t m p.2

/-- The controlled-NOT gate on two qubits, the control first: `|c, o⟩ ↦ |c, o + c⟩`. -/
def cnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if q.1 = p.1 ∧ q.2 = p.2 + p.1 then 1 else 0

private theorem s2_pow_four : s2 ^ 4 = 1 / 4 := by
  calc s2 ^ 4 = (s2 * s2) * (s2 * s2) := by ring
    _ = 1 / 4 := by rw [s2_mul_s2]; norm_num

private theorem measCovec_zero (s : Bool) (a : Fin 2) :
    measCovec 0 s a = s2 * czSign (if s then 1 else 0) a := by
  fin_cases a <;> cases s <;> simp [measCovec, czSign, sgn]

private theorem plus_apply (a : Fin 2) : plus a = s2 := by
  fin_cases a <;> rfl

/-- **The `CNOT` pattern** (Raussendorf, Browne and Briegel 2003; Danos, Kashefi and Panangaden
2007, Section 2): measuring `t` and `m` in the `X` basis with outcomes `s₁`, `s₂` leaves on the
control `c` and the output `o` the state `CNOT ψ`, up to the Pauli byproduct
`Z^{s₁} ⊗ Z^{s₁} X^{s₂}`, the sign `(-1)^{s₁ s₂}` and the amplitude `1/2`. -/
theorem cnotPattern_eq (s₁ s₂ : Bool) (ψ : Fin 2 × Fin 2 → ℂ) :
    cnotPattern s₁ s₂ ψ = ((1 / 2 : ℂ) * sgn (s₁ && s₂)) •
      ((zPow s₁ ⊗ₖ (zPow s₁ * xPow s₂)) *ᵥ (cnot *ᵥ ψ)) := by
  funext ⟨c, o⟩
  have hterm : ∀ t m : Fin 2, measCovec 0 s₁ t * measCovec 0 s₂ m * cnotPatternState ψ c t m o =
      s2 ^ 4 * (czSign (if s₁ then 1 else 0) t * czSign (if s₂ then 1 else 0) m *
        (czSign t m * czSign m o * czSign c m * ψ (c, t))) := fun t m => by
    rw [measCovec_zero, measCovec_zero, cnotPatternState, plus_apply, plus_apply]
    ring
  simp only [cnotPattern, hterm, ← Finset.mul_sum, s2_pow_four]
  cases s₁ <;> cases s₂ <;> fin_cases c <;> fin_cases o <;>
    simp [-mulVec_mulVec, Fin.sum_univ_two, czSign, mulVec, dotProduct, cnot, zPow, xPow,
      pauliX, pauliZ, sgn, Fintype.sum_prod_type, kroneckerMap_apply] <;> ring

/-- The squared norm of a two-qubit state. -/
noncomputable def normSq4 (ψ : Fin 2 × Fin 2 → ℂ) : ℝ := ∑ p, Complex.normSq (ψ p)

/-- **Each pair of outcomes of the `CNOT` pattern has probability `1/4`, whatever the input.** -/
theorem normSq4_cnotPattern (s₁ s₂ : Bool) (ψ : Fin 2 × Fin 2 → ℂ) :
    normSq4 (cnotPattern s₁ s₂ ψ) = normSq4 ψ / 4 := by
  rw [cnotPattern_eq]
  cases s₁ <;> cases s₂ <;>
    simp [-mulVec_mulVec, normSq4, Fin.sum_univ_two, mulVec, dotProduct, cnot, zPow, xPow,
      pauliX, pauliZ, sgn, Fintype.sum_prod_type, kroneckerMap_apply, Complex.normSq_mul] <;> ring

/-! ### Universality -/

/-- A `2 × 2` matrix indexed by `Fin 2`, as a matrix indexed by the bits `F2` of the library's
registers. -/
def toF2 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix F2 F2 ℂ :=
  Matrix.of fun a b => A ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩

private theorem sum_F2' {α : Type*} [AddCommMonoid α] (f : F2 → α) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- One measured qubit of the chain, `H R_z(-2φ)`, is the library's `H R_φ` up to a phase. -/
theorem toF2_hadamard_mul_rz (φ : ℝ) :
    toF2 (hadamard * rz (-2 * φ)) = cexp (φ * I) • (Qubit.hadamard * Qubit.rot φ) := by
  have h1 : cexp (φ * I) * cexp (-(φ * I)) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : cexp (φ * I) * cexp (φ * I) = cexp (2 * φ * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [toF2, hadamard, s2, rz, neg_mul, ofReal_neg, ofReal_mul, ofReal_ofNat, neg_neg,
      Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, Fin.sum_univ_two, Fin.isValue,
      cons_val_zero, cons_val_one, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl, Fin.zero_eta, Fin.mk_one, mul_one, mul_zero, add_zero,
      zero_add, Qubit.hadamard, smul_of, Qubit.rot, Matrix.smul_apply, Pi.smul_apply, zero_mul,
      pow_zero, smul_eq_mul, sum_F2', diagonal_apply_eq, pow_one, one_mul, ne_eq, one_ne_zero,
      zero_ne_one, not_false_eq_true, diagonal_apply_ne, Nat.reduceAdd, even_two, Even.neg_pow,
      one_pow, mul_neg, neg_inj] <;>
    first
      | linear_combination (-(↑√2 : ℂ)⁻¹) * h1
      | linear_combination ((↑√2 : ℂ)⁻¹) * h1
      | linear_combination (-(↑√2 : ℂ)⁻¹) * h2


/-- The rotation about the `X` axis is the rotation about the `Z` axis conjugated by `H`. -/
theorem hadamard_rot_hadamard (t : ℝ) :
    Qubit.hadamard * Qubit.rot t * Qubit.hadamard = Universality.rotAxis Universality.ex t := by
  have hH : Qubit.hadamard = I • Universality.su2H := by
    rw [Universality.su2H, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hH, Universality.rot_eq_rotAxis_ez, Universality.su2H_eq_su2OfAxis, Universality.rotAxis,
    Universality.rotAxis, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Universality.su2OfAxis_mul, Universality.su2OfAxis_mul, smul_smul, Complex.I_mul_I]
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [zero_mul, Universality.ez, Fin.isValue, cons_val_zero, mul_zero, cons_val_one,
      add_zero, cons_val, mul_one, zero_add, zero_sub, sub_self, neg_add_rev, neg_mul, sub_zero,
      mul_neg, neg_zero, sub_neg_eq_add, neg_add_cancel, Matrix.smul_apply,
      Universality.su2OfAxis_00, Universality.su2OfAxis_01, Universality.su2OfAxis_10,
      Universality.su2OfAxis_11, neg_neg, smul_eq_mul, one_mul, Universality.ex] <;>
    apply Complex.ext <;> simp only [neg_re, neg_im, neg_add_rev, neg_neg, neg_zero] <;>
    first
      | linear_combination (2 * Real.cos t) * hr
      | linear_combination (-2 * Real.sin t) * hr

/-- The gates implemented by measurement patterns on cluster states, on the register `ι`: the
global phases; on every qubit, the gate `H R_z(θ)` performed by one measured qubit of a
one-dimensional cluster state (`MBQC.teleStep_eq`, `MBQC.measChain_cluster`); and on every pair of
distinct qubits, the controlled-NOT performed by the four-qubit pattern
(`MBQC.cnotPattern_eq`). -/
def mbqcGates (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Matrix.unitaryGroup (ι → F2) ℂ) :=
  {U | ∃ μ : ℂ, ‖μ‖ = 1 ∧ U.val = μ • 1} ∪
    {U | ∃ (j : ι) (θ : ℝ), U.val = Qubit.onSite j (toF2 (hadamard * rz θ))} ∪
    {U | ∃ c t : ι, c ≠ t ∧ U.val = Clifford.cnot c t}

private theorem smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {μ : ℂ}
    (hμ : ‖μ‖ = 1) {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) :
    μ • A ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hA ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA, Complex.star_def,
    Complex.conj_mul', hμ]
  simp

private theorem rot_mem_unitaryGroup (t : ℝ) : Qubit.rot t ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Universality.rot_eq_rotAxis_ez]
  exact (Universality.rotAxis_mem_specialUnitaryGroup Universality.normSq3_ez t).1

/-- **Universality of measurement-based computation on cluster states** (Raussendorf and Briegel
2001; Raussendorf, Browne and Briegel 2003, Section III): on every finite register, every unitary
is a product of global phases, the single-qubit gates `H R_z(θ)` implemented by the measured
qubits of a one-dimensional cluster state, and the controlled-NOT gates implemented by the
four-qubit pattern. The single-qubit gates give all of `U(2)` by the Euler decomposition
`R_z R_x R_z` with `R_x = H R_z H`, and `CNOT` with `U(2)` is universal
(`Universality.unitary_mem_cnotSinglePhase_of_sitesAndPairs`). -/
theorem unitary_mem_closure_mbqcGates {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup (ι → F2) ℂ) : U ∈ Subgroup.closure (mbqcGates ι) := by
  set K := Subgroup.closure (mbqcGates ι)
  -- `P j A`: `A` is unitary and the gate `A` on qubit `j` is generated.
  let P : ι → Matrix F2 F2 ℂ → Prop := fun j A => ∃ hA : A ∈ Matrix.unitaryGroup F2 ℂ,
    (⟨Qubit.onSite j A, Universality.onSite_mem_unitaryGroup j hA⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ K
  have hcongr : ∀ {j A B}, A = B → P j A → P j B := by
    rintro j A B rfl h
    exact h
  have hmul : ∀ {j A B}, P j A → P j B → P j (A * B) := by
    rintro j A B ⟨hA, hPA⟩ ⟨hB, hPB⟩
    refine ⟨mul_mem hA hB, ?_⟩
    have heq : (⟨Qubit.onSite j (A * B),
        Universality.onSite_mem_unitaryGroup j (mul_mem hA hB)⟩ :
          Matrix.unitaryGroup (ι → F2) ℂ) =
        ⟨Qubit.onSite j A, Universality.onSite_mem_unitaryGroup j hA⟩ *
          ⟨Qubit.onSite j B, Universality.onSite_mem_unitaryGroup j hB⟩ :=
      Subtype.ext (Qubit.onSite_mul j A B).symm
    rw [heq]
    exact mul_mem hPA hPB
  have hphase : ∀ j {μ : ℂ}, ‖μ‖ = 1 → P j (μ • 1) := fun j μ hμ =>
    ⟨smul_mem_unitaryGroup hμ (one_mem _), Subgroup.subset_closure (Or.inl (Or.inl
      ⟨μ, hμ, by
        change Qubit.onSite j (μ • 1) = μ • 1
        rw [Universality.onSite_smul, Qubit.onSite_one]⟩))⟩
  have hHrot : ∀ j (φ : ℝ), P j (Qubit.hadamard * Qubit.rot φ) := by
    intro j φ
    have hgen : P j (toF2 (hadamard * rz (-2 * φ))) := by
      refine ⟨?_, Subgroup.subset_closure (Or.inl (Or.inr ⟨j, -2 * φ, rfl⟩))⟩
      rw [toF2_hadamard_mul_rz]
      exact smul_mem_unitaryGroup (Complex.norm_exp_ofReal_mul_I φ)
        (mul_mem Universality.qubitHadamard_mem_unitaryGroup (rot_mem_unitaryGroup φ))
    refine hcongr ?_ (hmul (hphase j (Complex.norm_exp_ofReal_mul_I (-φ))) hgen)
    rw [toF2_hadamard_mul_rz, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Complex.exp_add]
    simp
  have hHH : Qubit.hadamard * Qubit.hadamard = 1 := by
    have hH : star Qubit.hadamard = Qubit.hadamard := by
      ext a b
      rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
        simp [Qubit.hadamard, Matrix.star_apply, show (1 : F2).val = 1 from rfl]
    have := Unitary.star_mul_self_of_mem Universality.qubitHadamard_mem_unitaryGroup
    rwa [hH] at this
  have hrot0 : Qubit.rot 0 = 1 := by
    rw [Universality.rot_eq_rotAxis_ez, Universality.rotAxis_zero]
  have hH : ∀ j, P j Qubit.hadamard := fun j => hcongr (by rw [hrot0, Matrix.mul_one]) (hHrot j 0)
  have hrot : ∀ j (φ : ℝ), P j (Qubit.rot φ) := fun j φ =>
    hcongr (by rw [← Matrix.mul_assoc, hHH, Matrix.one_mul]) (hmul (hH j) (hHrot j φ))
  have hSU : ∀ j (W : Matrix.specialUnitaryGroup F2 ℂ), P j W := by
    intro j W
    have horth : Universality.dot3 Universality.ez Universality.ex = 0 := by
      simp [Universality.dot3, Universality.ez, Universality.ex]
    obtain ⟨α, β, γ, hW⟩ := Universality.su2Euler_of_orthogonal Universality.normSq3_ez
      Universality.normSq3_ex horth W
    have hW' : (W : Matrix F2 F2 ℂ) = Qubit.rot α *
        (Qubit.hadamard * Qubit.rot β * Qubit.hadamard) * Qubit.rot γ := by
      rw [hW, hadamard_rot_hadamard, Universality.rot_eq_rotAxis_ez,
        Universality.rot_eq_rotAxis_ez]
      rfl
    exact hcongr hW'.symm (hmul (hmul (hrot j α) (hmul (hmul (hH j) (hrot j β)) (hH j)))
      (hrot j γ))
  have hU2 : ∀ j (u : Matrix.unitaryGroup F2 ℂ), P j u := by
    intro j u
    have hdet_norm : ‖u.val.det‖ = 1 := by
      have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp u.property)
      rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose,
        Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul'] at h
      exact_mod_cast (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
        (by exact_mod_cast h)
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq u.val.det (n := Fintype.card F2)
      Fintype.card_pos
    have hμn : ‖μ‖ = 1 := by
      have h : ‖μ‖ ^ Fintype.card F2 = 1 := by rw [← norm_pow, hμ, hdet_norm]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp h
    have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμn
    have hsu : μ⁻¹ • u.val ∈ Matrix.specialUnitaryGroup F2 ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨smul_mem_unitaryGroup (by rw [norm_inv, hμn, inv_one]) u.property, ?_⟩
      rw [Matrix.det_smul, inv_pow, hμ, inv_mul_cancel₀]
      intro h
      rw [h] at hdet_norm
      simp at hdet_norm
    refine hcongr ?_ (hmul (hphase j hμn) (hSU j ⟨μ⁻¹ • u.val, hsu⟩))
    change μ • 1 * (μ⁻¹ • u.val) = u.val
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  have hle : Universality.cnotSinglePhaseSubgroup ι ≤ K := by
    rw [Universality.cnotSinglePhaseSubgroup, Subgroup.closure_le]
    rintro V ((⟨μ, hμ, hV⟩ | ⟨j, u, rfl⟩) | ⟨c, t, h, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨μ, hμ, hV⟩))
    · obtain ⟨_, hP⟩ := hU2 j u
      exact hP
    · exact Subgroup.subset_closure (Or.inr ⟨c, t, h, rfl⟩)
  exact hle (Universality.unitary_mem_cnotSinglePhase_of_sitesAndPairs U)

end MBQC
