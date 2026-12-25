/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SweepRule.Unitary.Gadget

/-!
# The measurement-free circuit with a persistent environment

After every step of the circuit of `Circuit.lean` an *arbitrary* operator acts on the qubits of all
faulty locations of the step and on an environment `E`, which is never renewed. If the fault set is
`Harmless`, the data decouple: the circuit maps `ψ ⊗ e` to `ψ ⊗ V e`, for every encoded state `ψ`,
with an operator `V` on the environment that does not depend on `ψ`.

* `decouples_of_harmless`: the statement for one fault set, with a reference system.
* `decouples_threshold`: **it holds except with the probability of `circuit_threshold`.**
* `decouples_mulVec`: the form for product states.

The proof expands the operators in Pauli operators (`SeqGadget.envBlock_mem_of_forall_pauli`,
Gottesman, Theorem 10.3). Every branch maps every encoded state to a multiple of itself.
-/

open Finset Matrix PersistentEnv
open scoped Kronecker

namespace SweepRule.Unitary

variable {L : ℕ} [NeZero L]

/-- The matrices that are scalars on the code space. -/
def scalars (L : ℕ) [NeZero L] : Submodule ℂ (Matrix (Dat L → F2) (Dat L → F2) ℂ) where
  carrier := {M | ∃ c : ℂ, ∀ ψ ∈ codeSp L, M *ᵥ ψ = c • ψ}
  add_mem' := by
    rintro M N ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, fun ψ hψ => by rw [add_mulVec, hc ψ hψ, hd ψ hψ, add_smul]⟩
  zero_mem' := ⟨0, fun ψ _ => by rw [zero_mulVec, zero_smul]⟩
  smul_mem' := by
    rintro a M ⟨c, hc⟩
    exact ⟨a * c, fun ψ hψ => by rw [smul_mulVec, hc ψ hψ, smul_smul]⟩

/-- **The circuit with an environment** `E`, for the states `ks` of the discarded ancillas. After
the step `i` (the step `i % 11` of the half round `i / 11`) the operator `U i` acts on the
ancillas, the data and the environment. There are `2 * (T + 1 + L)` half rounds. -/
noncomputable def envCirc {T : ℕ} (Φ : Finset (CLoc T L)) (ks : ℕ → Anc L → F2) {E : Type}
    [Fintype E] [DecidableEq E]
    (U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ) :
    Matrix ((Dat L → F2) × E) ((Dat L → F2) × E) ℂ :=
  (gadget Φ ks (2 * (T + L) + 1)).envEval fun i => U i

/-- **The data decouple from the environment** for the fault set `Φ`. After every step an arbitrary
operator acts on the faulty qubits of the step and on the environment `E` (`interactionsOn`: all
combinations of products `A ⊗ V` with `A` supported on these qubits). For all states `ks` of the
discarded ancillas there is an operator `V` on `E`, such that the circuit acts on the encoded states
as `1 ⊗ V`. Here the encoded data may be entangled with the environment and with a reference system
`R`. The operators may be different for different `ks`. -/
def Decouples {T : ℕ} (Φ : Finset (CLoc T L)) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (ks : ℕ → Anc L → F2)
    (U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ),
    (∀ i, U i ∈ interactionsOn (faultyAt Φ i)) → ∃ V : Matrix E E ℂ,
      ∀ (R : Type) [Fintype R] [DecidableEq R] (Ψ : ((Dat L → F2) × E) × R → ℂ),
        (∀ e r, IsCode fun y => Ψ ((y, e), r)) →
        (envCirc Φ ks U ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ Ψ =
          (((1 : Matrix (Dat L → F2) (Dat L → F2) ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ Ψ

/-- For a harmless fault set every Pauli branch is a scalar on the code space. -/
theorem pauliBranch_mem {T H : ℕ} (hH : 2 * (T + 1 + L) = H + 1) {Φ : Finset (CLoc T L)}
    (hΦ : Harmless Φ) (ks : ℕ → Anc L → F2) {P : Fin (11 * H + 11) → Pauli (Anc L ⊕ Dat L)}
    (hP : (gadget Φ ks H).toLocGadget.IsPauliFault univ P) :
    (gadget Φ ks H).toLocGadget.pauliBranch P ∈ scalars L := by
  obtain ⟨P', h1, h2⟩ : ∃ P' : ℕ → Pauli (Anc L ⊕ Dat L), (P = fun i : Fin _ => P' i) ∧
      ∀ i, (P' i).support ⊆ faultyAt Φ i := by
    refine ⟨fun i => if h : i < 11 * H + 11 then P ⟨i, h⟩ else 1,
      funext fun i => by simp, fun i => ?_⟩
    beta_reduce
    by_cases h : i < 11 * H + 11
    · rw [dite_eq_left h]
      exact hP.1 ⟨i, h⟩ (mem_univ _)
    · rw [dite_eq_right h]
      intro q hq
      simp at hq
  obtain ⟨κ, hκ⟩ := hΦ _ (compat_frames h2)
  obtain ⟨s, -, hs⟩ := hκ ks
  have h4 : ∀ ψ ∈ codeSp L, ∃ c : ℂ,
      ((gadget Φ ks H).eval fun i => Pauli.toMatrix (P' i)).mulVecLin ψ = c • ψ := fun ψ hψ => by
    obtain ⟨c, -, hc⟩ := gadget_mulVec Φ ks H P' ψ
    have h3 := hs ψ hψ
    rw [hH] at h3
    rw [mulVecLin_apply, hc, h3]
    split_ifs
    · exact ⟨c * s, smul_smul _ _ _⟩
    · exact ⟨0, by rw [smul_zero, zero_smul]⟩
  rw [h1]
  exact exists_scalar h4

/-- **For a harmless fault set the data decouple from the environment.** -/
theorem decouples_of_harmless {T : ℕ} {Φ : Finset (CLoc T L)} (hΦ : Harmless Φ) :
    Decouples Φ := by
  intro E _ _ ks U hU
  have h : ∀ e e', envBlock (envCirc Φ ks U) e e' ∈ scalars L := fun e e' =>
    SeqGadget.envBlock_mem_of_forall_pauli _ (Φ := univ)
      (fun P hP => pauliBranch_mem (by ring) hΦ ks hP)
      (fun i => Submodule.span_mono (by
        rintro _ ⟨A, V, hA, rfl⟩
        exact ⟨A, V, fun _ => hA, fun h => absurd (mem_univ _) h, rfl⟩) (hU i)) e e'
  choose V hV using h
  refine ⟨Matrix.of V, fun R _ _ Ψ hΨ => funext fun ⟨⟨y, e⟩, r⟩ => ?_⟩
  have h1 : ∀ e', ∑ x, envCirc Φ ks U (y, e) (x, e') * Ψ ((x, e'), r) = V e e' * Ψ ((y, e'), r) :=
    fun e' => congrFun (hV e e' _ (hΨ e' r)) y
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
    of_apply]
  rw [sum_comm, sum_congr rfl fun e' _ => h1 e', sum_comm]
  simp

/-- **The data decouple, for product states**: the circuit maps `ψ ⊗ e` to `ψ ⊗ V e` for every
encoded state `ψ` and every state `e` of the environment. -/
theorem decouples_mulVec {T : ℕ} {Φ : Finset (CLoc T L)} (hΦ : Decouples Φ) {E : Type}
    [Fintype E] [DecidableEq E] (ks : ℕ → Anc L → F2)
    {U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
    (hU : ∀ i, U i ∈ interactionsOn (faultyAt Φ i)) :
    ∃ V : Matrix E E ℂ, ∀ ψ : Vec (Dat L), IsCode ψ → ∀ e : E → ℂ,
      envCirc Φ ks U *ᵥ (fun p => ψ p.1 * e p.2) = fun p => ψ p.1 * (V *ᵥ e) p.2 := by
  obtain ⟨V, hV⟩ := hΦ E ks U hU
  refine ⟨V, fun ψ hψ e => funext fun ⟨y, a⟩ => ?_⟩
  have h := congrFun (hV Unit (fun q => ψ q.1.1 * e q.1.2) fun b _ => by
    have h1 : (fun y => ψ y * e b) = e b • ψ := funext fun y => mul_comm _ _
    exact h1 ▸ (codeSp L).smul_mem (e b) hψ) ((y, a), ())
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_one, ite_mul, one_mul, zero_mul, univ_unique, sum_singleton, ite_true] at h ⊢
  rw [h, sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

open Classical in
/-- **A local circuit without measurement for Toom's rule on the 4D toric code protects the encoded
state from arbitrary operators on the faulty locations.**

The random set `Φ` of faulty locations is local stochastic with the rate `p ≤ r ^ 7`, on `T` rounds,
and `L + 1` rounds without faults follow, as in `circuit_threshold`. Except with the probability on
the right, the fault set satisfies `Decouples`: whatever operators act after every step on the
faulty qubits and on an environment that is never renewed, the circuit maps `ψ ⊗ e` to `ψ ⊗ V e` for
all encoded states `ψ`, also with a reference system.

*Noise models.* This is the model of Aharonov and Ben-Or, arXiv:quant-ph/9906129, Section 2.10: a
random fault path, then "a general operator on the environment and the set of qubits in the fault
path at that time step". (Their bound on the probability of a fault path has a constant factor,
which is not included here.) It contains the adversarial independent stochastic noise of Aliferis,
Gottesman and Preskill, arXiv:quant-ph/0504218.

*Not covered.* Noise without a probability on fault paths: channels close to the identity
(Aharonov and Ben-Or, Sections 2.8 and 8), for example small systematic rotations or amplitude
damping, and the local noise of Aliferis, Gottesman and Preskill, Section 11, where a sum of fault
paths has a small norm. The discarded ancillas are in basis states `ks`, on which the operators may
depend, but no operator acts on them coherently after they are discarded. That
isometric interactions give `∑ Vᴴ V = 1`, summed over `ks`, is not stated. The encoded state at the
start is perfect. The statement is about operators for a fixed fault set. The trace distance for the
mixture over `Φ` is not stated. -/
theorem decouples_threshold (hL : 8 ≤ L) {T : ℕ} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r ≤ 1)
    (hpr : p ≤ r ^ 7) (hθ : causes * r ≤ Dim.thresholdRate 4) {w : Finset (CLoc T L) → ℝ}
    (hw : IsLocalStochastic w fun _ => p) :
    ∑ Φ with ¬ Decouples Φ, w Φ ≤
      2 * ((T + 1 : ℕ) * L ^ 4 * (causes * r / Dim.thresholdRate 4) ^
        (((L / 4 : ℕ) : ℝ) / (2 * Dim.rate 4 * Dim.placeCount 4)))  := by
  refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ).trans
    (circuit_threshold hL hp hr hr1 hpr hθ hw)
  exact mem_filter.2 ⟨mem_univ _, fun h => (mem_filter.1 hΦ).2 (decouples_of_harmless h)⟩

end SweepRule.Unitary
