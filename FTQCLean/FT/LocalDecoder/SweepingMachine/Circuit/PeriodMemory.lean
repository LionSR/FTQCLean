/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodAmplitudes
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.BathMemory

/-!
# The local memory with noise periods

A round of the syndrome extraction has seven noise periods: after the preparations, after each of
the four layers of gates, before the readout, and for the data qubits at the end of the round. The
locations with `stepOf s = k` belong to the period `k`. In a period all its locations can interact
with the environment at the same time; the environment is common to all periods and rounds. The
ideal operations between the periods are instantaneous.

* `PeriodNoise p`: the operators of the seven periods of a round, with the amplitudes of their fault
  paths, locally bounded with the rate `p`.
* `periodMemory`: the circuit with these operators.
* `amplitudes_memory`: the amplitudes of the fault paths of the circuit.
* `period_memory`: **the translation-invariant memory of `bath_memory` for noise periods.**
  `HamiltonianMemory.lean` has periods with a Hamiltonian.

The limits are those of `BathMemory.lean`, except that the locations of a period need not act one
after the other.
-/

open Finset Matrix SignedNoise LocalFamilies BathFamilies BathAmplitudes PeriodAmplitudes
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK memoryOperator dataOperator recordEquiv)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The locations of the period `k`. -/
noncomputable def stepSet (L k : ℕ) : Finset (Slot L) :=
  (slots L).toFinset.filter fun s => stepOf s = k

/-- **The noise of a round**: for every period its operator on qubits and environment, and the
amplitudes of its fault paths. -/
structure PeriodNoise (L : ℕ) (E : Type) [Fintype E] (p : ℝ) where
  /-- the operators of the periods `0, …, 5` -/
  U : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ
  /-- the operator of the last period, for the data qubits -/
  D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  /-- the amplitudes of the fault paths of the periods `0, …, 5` -/
  pathU : ℕ → Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ
  /-- the amplitudes of the fault paths of the last period -/
  pathD : Finset (Slot L) → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  amplitudes : ∀ k < 6, Amplitudes (R := Unit) (stepSet L k) p (fun Φ _ => pathU k Φ)
    (fun _ => U k) fun _ => layerOp k
  amplitudes_data : Amplitudes (R := Unit) (stepSet L 6) p (fun Φ _ => pathD Φ) (fun _ => D)
    fun _ => idleOp

/-- The operators of a round for operators of the periods. -/
noncomputable def periodRound (U : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ) (r : Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  D * (onSystem E (readK r) * (U 5 * (U 4 * (onSystem E (matchK L .west) * (U 3 *
    (onSystem E (matchK L .south) * (U 2 * (onSystem E (matchK L .north) *
      (U 1 * (onSystem E (matchK L .east) * (U 0 * onSystem E (prepK L))))))))))))

/-- **The circuit** for the operators of the periods in all rounds, with a perfect syndrome
measurement at the end. -/
noncomputable def periodMemory : ∀ {T : ℕ}, (Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ) →
    (Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ) →
    (Fin (T + 1) → Anc L → F2) → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  | 0, _, _, rs => onSystem E (dataOperator ((recordEquiv L).symm (rs 0)))
  | _ + 1, U, D, rs => periodMemory (fun t => U t.succ) (fun t => D t.succ) (fun t => rs t.succ) *
      periodRound (U 0) (D 0) (rs 0)

/-! ### The amplitudes of the circuit -/

section Compose

variable {S X R : Type} [DecidableEq S] [Zero X] [DecidableEq X] [Fintype R] {n m l : Type}
  [Fintype n] [Fintype m] [Fintype l] {A A' : Finset S} {p : ℝ}

omit [DecidableEq E] in
/-- An operator after a period. -/
theorem amplitudes_unit_mul (hd : Disjoint A A') {K : Finset S → Matrix (n × E) (m × E) ℂ}
    {W : Matrix (n × E) (m × E) ℂ} {f : (S → X → ℂ) → Matrix n m ℂ}
    {K' : Finset S → R → Matrix (m × E) (l × E) ℂ} {W' : R → Matrix (m × E) (l × E) ℂ}
    {g : R → (S → X → ℂ) → Matrix m l ℂ}
    (h : Amplitudes (R := Unit) A p (fun Φ _ => K Φ) (fun _ => W) fun _ => f)
    (h' : Amplitudes A' p K' W' g) :
    Amplitudes (A ∪ A') p (fun Φ r => K Φ * K' Φ r) (fun r => W * W' r) fun r v => f v * g r v :=
  (h.mul hd h').reindex (Equiv.punitProd R).symm

omit [DecidableEq E] in
/-- A period before a measurement. -/
theorem amplitudes_mul_unit (hd : Disjoint A A') {K : Finset S → R → Matrix (n × E) (m × E) ℂ}
    {W : R → Matrix (n × E) (m × E) ℂ} {f : R → (S → X → ℂ) → Matrix n m ℂ}
    {K' : Finset S → Matrix (m × E) (l × E) ℂ} {W' : Matrix (m × E) (l × E) ℂ}
    {g : (S → X → ℂ) → Matrix m l ℂ} (h : Amplitudes A p K W f)
    (h' : Amplitudes (R := Unit) A' p (fun Φ _ => K' Φ) (fun _ => W') fun _ => g) :
    Amplitudes (A ∪ A') p (fun Φ r => K Φ r * K' Φ) (fun r => W r * W') fun r v => f r v * g v :=
  (h.mul hd h').reindex (Equiv.prodPUnit R).symm

end Compose

omit [DecidableEq E] in
theorem amplitudes_period {p : ℝ} {k : ℕ} {U : Matrix (Bits L × E) (Bits L × E) ℂ}
    {V : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ}
    (hU : Amplitudes (X := Label) (R := Unit) (stepSet L k) p (fun Φ _ => V Φ) (fun _ => U)
      fun _ => layerOp k)
    {K : Finset (Slot L) → Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {W : Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {f : (Slot L → Coef) → Matrix (Bits L) (Toric.Edge L → F2) ℂ}
    (h : Amplitudes (R := Unit) (before L k) p (fun Φ _ => K Φ) (fun _ => W) fun _ => f) :
    Amplitudes (R := Unit) (before L (k + 1)) p (fun Φ _ => V Φ * K Φ) (fun _ => U * W)
      fun _ v => layerOp k v * f v := by
  rw [← before_succ]
  exact amplitudes_unit_mul (disjoint_before k) hU h

theorem amplitudes_match {p : ℝ} {A : Finset (Slot L)} (d)
    {K : Finset (Slot L) → Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {W : Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {f : (Slot L → Coef) → Matrix (Bits L) (Toric.Edge L → F2) ℂ}
    (h : Amplitudes (R := Unit) A p (fun Φ _ => K Φ) (fun _ => W) fun _ => f) :
    Amplitudes (R := Unit) A p (fun Φ _ => onSystem E (matchK L d) * K Φ)
      (fun _ => onSystem E (matchK L d) * W) fun _ v => matchK L d * f v := by
  have h0 := amplitudes_const (S := Slot L) (X := Label) (E := E) (R := Unit) p
    (C := fun _ => matchK L d) (by simpa using isometry_matchK d)
  have h1 := amplitudes_unit_mul (Finset.disjoint_empty_left A) h0 h
  rwa [empty_union] at h1

theorem amplitudes_round {p : ℝ} (N : PeriodNoise L E p) :
    Amplitudes (univ : Finset (Slot L)) p
      (fun Φ => periodRound (fun k => N.pathU k Φ) (N.pathD Φ)) (periodRound N.U N.D)
        fun r v => noisyRound v r := by
  have h0 : Amplitudes (R := Unit) (before L 0) p (fun _ _ => onSystem E (prepK L))
      (fun _ => onSystem E (prepK L)) fun _ (_ : Slot L → Coef) => prepK L := by
    rw [before_zero]
    exact amplitudes_const (S := Slot L) (X := Label) (E := E) (R := Unit) p
      (C := fun _ => prepK L) (by simpa using isometry_prepK)
  have h1 := amplitudes_period (N.amplitudes 5 (by norm_num)) <|
    amplitudes_period (N.amplitudes 4 (by norm_num)) <| amplitudes_match .west <|
    amplitudes_period (N.amplitudes 3 (by norm_num)) <| amplitudes_match .south <|
    amplitudes_period (N.amplitudes 2 (by norm_num)) <| amplitudes_match .north <|
    amplitudes_period (N.amplitudes 1 (by norm_num)) <| amplitudes_match .east <|
    amplitudes_period (N.amplitudes 0 (by norm_num)) h0
  have h2 := amplitudes_mul_unit (Finset.disjoint_empty_left _)
    (amplitudes_const (S := Slot L) (X := Label) (E := E) p (complete_readK (L := L))) h1
  rw [empty_union] at h2
  have h3 := amplitudes_unit_mul (disjoint_before 6) N.amplitudes_data h2
  rw [before_succ, before_seven] at h3
  exact h3

/-- **The amplitudes of the fault paths of the circuit.** -/
theorem amplitudes_memory {p : ℝ} (N : Fin T → PeriodNoise L E p) :
    ∃ K : Finset (Fin T × Slot L) → (Fin (T + 1) → Anc L → F2) →
        Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ,
      Amplitudes univ p K (periodMemory (fun t => (N t).U) fun t => (N t).D)
        fun rs v => noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs) := by
  classical
  induction T with
  | zero =>
    have h := (amplitudes_const (S := Fin 0 × Slot L) (X := Label) (E := E) p
      (complete_dataOperator (L := L))).reindex (Equiv.funUnique (Fin 1) (Anc L → F2))
    have hu : (∅ : Finset (Fin 0 × Slot L)) = univ := by ext ⟨t, _⟩; exact t.elim0
    rw [hu] at h
    exact ⟨_, h⟩
  | succ T ih =>
    obtain ⟨K, hK⟩ := ih fun t => N t.succ
    let i₁ : Fin T × Slot L → Fin (T + 1) × Slot L := fun l => (l.1.succ, l.2)
    let i₀ : Slot L → Fin (T + 1) × Slot L := fun s => (0, s)
    have hi₁ : Function.Injective i₁ := fun a b h => by
      obtain ⟨h4, h5⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.succ_injective _ h4) h5
    have hi₀ : Function.Injective i₀ := fun a b h => (Prod.mk.inj h).2
    have hd : Disjoint ((univ : Finset (Fin T × Slot L)).image i₁) (univ.image i₀) := by
      refine Finset.disjoint_left.2 fun x h h' => ?_
      obtain ⟨l, -, rfl⟩ := mem_image.1 h
      obtain ⟨s, -, e⟩ := mem_image.1 h'
      exact Fin.succ_ne_zero _ (Prod.mk.inj e).1.symm
    have hu : (univ : Finset (Fin T × Slot L)).image i₁ ∪ univ.image i₀ = univ := by
      refine eq_univ_of_forall fun ⟨t, s⟩ => ?_
      refine Fin.cases ?_ (fun t => ?_) t
      · exact mem_union_right _ (mem_image.2 ⟨s, mem_univ _, rfl⟩)
      · exact mem_union_left _ (mem_image.2 ⟨(t, s), mem_univ _, rfl⟩)
    have h := ((hK.map hi₁).mul hd ((amplitudes_round (N 0)).map hi₀)).reindex
      ((Fin.consEquiv fun _ => Anc L → F2).symm.trans (Equiv.prodComm _ _))
    rw [hu] at h
    have hf : (fun (rs : Fin (T + 2) → Anc L → F2) (v : Fin (T + 1) × Slot L → Coef) =>
        noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs)) = fun rs v =>
          noisyMemory (List.ofFn fun t s => v (i₁ (t, s))) (List.ofFn fun t => rs t.succ) *
            noisyRound (fun s => v (i₀ s)) (rs 0) := by
      funext rs v
      rw [List.ofFn_succ, show List.ofFn rs = rs 0 :: List.ofFn fun t => rs t.succ from
        List.ofFn_succ]
      rfl
    rw [hf]
    exact ⟨_, h⟩

theorem noisyMemory_basis (ω : Fin T × Slot L → Label) (rs : List (Anc L → F2)) :
    noisyMemory (List.ofFn fun t s => basis ω (t, s)) rs =
      memoryOperator (List.ofFn fun t => roundFaults fun s => ω (t, s)) rs := by
  rw [noisyMemory_expand]
  rw [sum_eq_single_of_mem (fun t s => ω (t, s)) (mem_univ _) fun ω' _ hne => ?_]
  · simp [basis]
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
    obtain ⟨s, hs⟩ := Function.ne_iff.1 ht
    have h : ∏ t, ∏ s, basis ω (t, s) (ω' t s) = 0 :=
      prod_eq_zero (mem_univ t) (prod_eq_zero (mem_univ s) (Pi.single_eq_of_ne hs _))
    rw [h, zero_smul]

/-! ### The memory -/

variable [NeZero L]

/-- The operator for the records `rs`: the circuit and the correction. -/
noncomputable def periodKraus {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (U : Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ)
    (rs : Fin (T + 1) → Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  onSystem E (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) * periodMemory U D rs

/-- **The state of the data qubits** after the circuit and the correction, if the environment starts
in the state `e`. -/
noncomputable def periodState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (U : Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ)
    (ψ : (Toric.Edge L → F2) → ℂ) (e : E → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ q : (Fin (T + 1) → Anc L → F2) × E,
    vecMulVec (fun x => (periodKraus M ℓ U D q.1 *ᵥ withBath ψ e) (x, q.2))
      (star fun x => (periodKraus M ℓ U D q.1 *ᵥ withBath ψ e) (x, q.2))

/-- **Good fault paths restore the state.** -/
theorem good_span {h2 : 2 ≤ L} {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ}
    {Φ : Finset (Fin T × Slot L)} (hΦ : ¬ PhysicalFails h2 M ℓ Φ)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace) (e : E → ℂ)
    (rs : Fin (T + 1) → Anc L → F2) (i : E)
    {K : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ}
    (hK : K ∈ faultSpan E (fun v : Fin T × Slot L → Coef =>
      noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs)) Φ) :
    ∃ c : ℂ, (fun x => ((onSystem E (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) * K) *ᵥ
      withBath ψ e) (x, i)) = c • ψ := by
  classical
  induction hK using Submodule.span_induction with
  | mem K hK =>
    obtain ⟨ω, B', hω, rfl⟩ := hK
    have h4 : Restores h2 M ℓ T (List.ofFn fun t => roundFaults fun s => ω (t, s)) := by
      by_contra hno
      exact hΦ ⟨_, at_roundFaults hω, hno⟩
    obtain ⟨c, hc, -⟩ := h4 ψ hψ (List.ofFn rs)
    rw [mulVec_mulVec] at hc
    refine ⟨c * (B' *ᵥ e) i, funext fun x => ?_⟩
    beta_reduce
    rw [noisyMemory_basis, ← mul_kronecker_mul, Matrix.one_mul, kronecker_mulVec_withBath, hc,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  | zero => exact ⟨0, by funext x; simp⟩
  | add K K' _ _ h h' =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := h'
    refine ⟨c + c', funext fun x => ?_⟩
    rw [Matrix.mul_add, add_mulVec, Pi.add_apply, congrFun hc x, congrFun hc' x, add_smul]
    rfl
  | smul a K _ h =>
    obtain ⟨c, hc⟩ := h
    refine ⟨a * c, funext fun x => ?_⟩
    rw [Matrix.mul_smul, smul_mulVec, Pi.smul_apply, congrFun hc x, mul_smul]
    rfl

/-- The correction does not change norms. -/
theorem nsq_correction {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (K : (Fin (T + 1) → Anc L → F2) → Matrix ((Toric.Edge L → F2) × E)
      ((Toric.Edge L → F2) × E) ℂ) (x : (Toric.Edge L → F2) × E → ℂ) :
    nsq (fun rs => (onSystem E (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) * K rs) *ᵥ x) =
      nsq fun rs => K rs *ᵥ x := by
  unfold nsq
  refine sum_congr rfl fun rs _ => ?_
  have hU := (Unitary.mem_iff.1 (Pauli.toMatrix_mem_unitaryGroup
    (correction M ℓ T (List.ofFn rs)))).1
  rw [star_eq_conjTranspose] at hU
  have h := preserves_of_complete (E := E) (R := Unit)
    (K := fun _ => Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) (by simpa using hU)
    (K rs *ᵥ x)
  rw [nsq_unit, mulVec_mulVec] at h
  exact h

open scoped ComplexOrder in
/-- **A translation-invariant memory for the toric code with noise periods.** The machine and the
bound are those of `bath_memory`. In each of the seven noise periods of a round all locations of the
period may interact at the same time with one environment `E`, which is the same for all periods and
rounds. The amplitudes of the fault paths of every period are locally bounded with the rate
`exp(-A)`, `A ≥ 578`. The operations between the periods are ideal and instantaneous. -/
theorem period_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 578 ≤ A → ∀ (E : Type) [Fintype E] [DecidableEq E]
        (N : Fin T → PeriodNoise L E (Real.exp (-A))),
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
        ∀ e : E → ℂ, star e ⬝ᵥ e = 1 →
          traceDistance (vecMulVec ψ (star ψ))
            (periodState M ℓ (fun t => (N t).U) (fun t => (N t).D) ψ e) ≤
              192 * (T * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  classical
  set m := Nat.log 128 (L / 5000) with hm
  have hpos : L / 5000 ≠ 0 := by omega
  have h1 : 128 ^ m ≤ L / 5000 := Nat.pow_log_le_self _ hpos
  have h2 : 5000 * 128 ^ m ≤ L := by omega
  have h3 : L < 5000 * 128 ^ (m + 1) := by
    have : L / 5000 < 128 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  have hone : 1 ≤ 128 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30, card_planeState_le h2,
    by omega, fun T A hA E _ _ N ψ hψ hψ1 e he => ?_⟩
  set M := planeSweeper m
  set ℓ := 2000 * 128 ^ m + 30
  have hL2 : 2 ≤ L := by omega
  have hΨ := withBath_dotProduct hψ1 he
  obtain ⟨K, hK⟩ := amplitudes_memory N
  let C : (Fin (T + 1) → Anc L → F2) → Matrix ((Toric.Edge L → F2) × E)
    ((Toric.Edge L → F2) × E) ℂ := fun rs =>
      onSystem E (Pauli.toMatrix (correction M ℓ T (List.ofFn rs)))
  let y : Finset (Fin T × Slot L) → (Fin (T + 1) → Anc L → F2) × E → (Toric.Edge L → F2) → ℂ :=
    fun Φ q x => ((C q.1 * K Φ q.1) *ᵥ withBath ψ e) (x, q.2)
  have hsum : ∀ (s : Finset (Finset (Fin T × Slot L))) q, ∑ Φ ∈ s, y Φ q = fun x =>
      ((C q.1 * ∑ Φ ∈ s, K Φ q.1) *ᵥ withBath ψ e) (x, q.2) := by
    intro s q
    funext x
    rw [Matrix.mul_sum, sum_mulVec, Finset.sum_apply, Finset.sum_apply]
  have hall : ∀ q, ∑ Φ, y Φ q = fun x => (periodKraus M ℓ (fun t => (N t).U) (fun t => (N t).D)
      q.1 *ᵥ withBath ψ e) (x, q.2) := by
    intro q
    rw [hsum, ← powerset_univ, hK.total]
    rfl
  have hy : ∀ Q, nsq (fun q => ∑ Φ with Q ⊆ Φ, y Φ q) ≤ (Real.exp (-A) ^ #Q) ^ 2 := by
    intro Q
    simp only [hsum]
    rw [nsq_slice fun rs => (C rs * ∑ Φ with Q ⊆ Φ, K Φ rs) *ᵥ withBath ψ e,
      nsq_correction M ℓ fun rs => ∑ Φ with Q ⊆ Φ, K Φ rs]
    have hb := (hK.bounded Q (subset_univ Q)).2 (withBath ψ e)
    rwa [powerset_univ, hΨ, Complex.one_re, mul_one] at hb
  have htotal : ∑ q, star (∑ Φ, y Φ q) ⬝ᵥ ∑ Φ, y Φ q = 1 := by
    have h4 : nsq (fun q => ∑ Φ, y Φ q) = 1 := by
      simp only [hall]
      rw [nsq_slice fun rs => periodKraus M ℓ (fun t => (N t).U) (fun t => (N t).D) rs *ᵥ
        withBath ψ e]
      exact (nsq_correction M ℓ _ _).trans ((hK.preserves _).trans (by rw [hΨ, Complex.one_re]))
    refine Complex.ext ?_ ?_
    · rw [Complex.re_sum]; exact h4
    · rw [Complex.im_sum, Complex.one_im]
      exact sum_eq_zero fun q _ =>
        (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (∑ Φ, y Φ q))).2.symm
  have hstate : periodState M ℓ (fun t => (N t).U) (fun t => (N t).D) ψ e =
      ∑ q, vecMulVec (∑ Φ, y Φ q) (star (∑ Φ, y Φ q)) := by
    simp only [hall]; rfl
  obtain ⟨Bad, ε, hexp, hε, hgood⟩ :=
    exists_expands_fails hL2 h2 T (Real.exp_nonneg _) (exp_neg_le_threshold hA)
  rw [hstate]
  have hmain := traceDistance_le_of_amplitudes hψ1 hy (Real.exp_nonneg _) hexp
    (fun Φ hΦ q => good_span (hgood Φ hΦ) hψ e q.1 q.2 (by
      have h5 := hK.mem Φ q.1; rwa [inter_univ] at h5)) htotal
  have htriv : traceDistance (vecMulVec ψ (star ψ))
      (∑ q, vecMulVec (∑ Φ, y Φ q) (star (∑ Φ, y Φ q))) ≤ 1 := by
    have htr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hψ1]
    have htr' : (∑ q, vecMulVec (∑ Φ, y Φ q) (star (∑ Φ, y Φ q))).trace = 1 := by
      rw [trace_sum, ← htotal]
      exact sum_congr rfl fun q _ => by rw [trace_vecMulVec, dotProduct_comm]
    refine (IndependentNoise.traceDistance_le_re_trace (posSemidef_vecMulVec_self_star ψ)
      (posSemidef_sum _ fun q _ => posSemidef_vecMulVec_self_star _)
      (htr.trans htr'.symm)).trans ?_
    rw [htr, Complex.one_re]
  set D := traceDistance (vecMulVec ψ (star ψ))
    (∑ q, vecMulVec (∑ Φ, y Φ q) (star (∑ Φ, y Φ q)))
  have h5 := channel_bound_le (T := T) h3 hA (x := 2 / 3 * D) (by linarith) (by linarith)
  linarith

end LocalDecoder.Sweep.Circuit
