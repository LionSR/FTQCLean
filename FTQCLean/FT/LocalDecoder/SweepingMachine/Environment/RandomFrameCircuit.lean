/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.PeriodMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.RandomFrameMemory

/-!
# The circuit with a long-range interaction between random frames

`random_frame_memory` is a theorem about a distribution of Pauli errors. Here the interaction is
an operator in the circuit.

* `endMemory`, `frameState`: the syndrome extraction in which the data qubits evolve with the
  Hamiltonian `pairHamiltonian J` at the end of every round, between fresh uniform bit flips and the
  same bit flips; the decoded state is averaged over the bit flips, the records and the other noise.
* `frameState_eq`: this state is the state for the Pauli errors `frameLaw J R`.
* `random_frame_hamiltonian_memory`: **the local memory works for this Hamiltonian for every
  `α > 1`** and a small strength, uniformly in `L`.

The comparison with other work is in
`FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.RandomFrameMemory`.

## Limits

* The frames are an assumption: active, fresh in every round, and without faults that depend on
  them. Without frames nothing is proved here for `α ≤ 2`.
* Only `Z_a Z_b` terms between data qubits, in one waiting period of each round, without an
  environment. The other noise is a Pauli noise.
-/

open Finset Matrix PairPhases LocalFamilies QAuth

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Slot install memoryOperator dataOperator recordEquiv faultyOperator
  dataPauli matchK prepK readK)

variable {L T : ℕ}

/-! ### `Z` errors at the end of a round -/

open Classical in
/-- The labels of `Z` errors on the data qubits `E` at the end of a round. -/
noncomputable def endLabels (E : Finset (Toric.Edge L)) (s : Slot L) : Label :=
  if ∃ e ∈ E, s = .finalIdle e then (0, fun _ => 1) else 0

theorem endLabels_of_step {E : Finset (Toric.Edge L)} {s : Slot L} (h : stepOf s ≠ 6) :
    endLabels E s = 0 := by
  refine ite_eq_right ?_
  rintro ⟨e, -, rfl⟩
  exact h rfl

/-- Pauli operators with the same `X` and `Z` part differ by a phase. -/
theorem exists_phase {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Pauli ι} (hx : P.x = Q.x)
    (hz : P.z = Q.z) : ∃ c : ℂ, ‖c‖ = 1 ∧ Pauli.toMatrix P = c • Pauli.toMatrix Q := by
  refine ⟨Complex.I ^ P.phase.val * (Complex.I ^ Q.phase.val)⁻¹, by simp, ?_⟩
  have h0 : Complex.I ^ Q.phase.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  ext t s
  rw [Matrix.smul_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply, hx, hz, smul_eq_mul]
  split_ifs
  · field_simp
  · rw [mul_zero]

/-- The Pauli operator of the waiting data qubits of a round. -/
noncomputable def idlePauli (ω : Slot L → Label) : Pauli (Toric.Edge L) :=
  ((slots L).map fun s => if stepOf s = 6 then dataPauli (wirePauli s (ω s)) else 1).prod

theorem idleOp_eq (ω : Slot L → Label) :
    idleOp (basis ω) = Pauli.toMatrix (idlePauli ω) := by
  rw [idlePauli, map_list_prod, List.map_map, idleOp]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [Function.comp_apply, dataOp_basis]
  split_ifs
  exacts [rfl, (map_one _).symm]

theorem idlePauli_parts (ω : Slot L → Label) :
    (idlePauli ω).x = ∑ s, (if stepOf s = 6 then dataPauli (wirePauli s (ω s)) else 1).x ∧
      (idlePauli ω).z = ∑ s, (if stepOf s = 6 then dataPauli (wirePauli s (ω s)) else 1).z := by
  have key : ∀ (l : List (Slot L)) (F : Slot L → Pauli (Toric.Edge L)),
      (l.map F).prod.x = (l.map fun s => (F s).x).sum ∧
        (l.map F).prod.z = (l.map fun s => (F s).z).sum := by
    intro l F
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons s l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, GenPauli.mul_x, GenPauli.mul_z,
        ih.1, ih.2, and_self]
  have h := key (slots L) fun s => if stepOf s = 6 then dataPauli (wirePauli s (ω s)) else 1
  exact ⟨h.1.trans (sum_map_toList _ _), h.2.trans (sum_map_toList _ _)⟩

/-- The Pauli operator of a waiting data qubit. -/
def idlePart (s : Slot L) (a : Label) : Pauli (Toric.Edge L) :=
  if stepOf s = 6 then dataPauli (wirePauli s a) else 1

theorem idlePart_add (s : Slot L) (a b : Label) :
    (idlePart s (a + b)).x = (idlePart s a).x + (idlePart s b).x ∧
      (idlePart s (a + b)).z = (idlePart s a).z + (idlePart s b).z := by
  unfold idlePart
  split_ifs with h
  · rcases s with w | ⟨d, v⟩ | v | e | e
    · exact absurd h (by simp [stepOf])
    · exact absurd h (by have := (layerOf d).isLt; simp only [stepOf]; omega)
    · exact absurd h (by simp [stepOf])
    all_goals
      constructor <;> funext e' <;>
        simp only [dataPauli, wirePauli, Toric.Extraction.data, Sum.elim_inr,
          Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.single_add]
  · constructor <;> funext e' <;> exact (add_zero (0 : F2)).symm

theorem sum_idlePart_endLabels (E : Finset (Toric.Edge L)) :
    ∑ s, (idlePart s (endLabels E s)).x = 0 ∧ ∑ s, (idlePart s (endLabels E s)).z = F2.indicator E
        := by
  have h0 : ∀ s : Slot L, (∀ e, s ≠ .finalIdle e) → endLabels E s = 0 := fun s hs =>
    ite_eq_right fun ⟨e, _, h⟩ => hs e h
  have hz : ∀ s : Slot L, (idlePart s 0).x = 0 ∧ (idlePart s 0).z = 0 := fun s => by
    have h := idlePart_add s 0 0
    rw [add_zero] at h
    exact ⟨left_eq_add.1 h.1, left_eq_add.1 h.2⟩
  have hf : ∀ e : Toric.Edge L, endLabels E (.finalIdle e) =
      if e ∈ E then (0, fun _ => 1) else 0 := fun e => by
    unfold endLabels
    congr 1
    exact propext ⟨fun ⟨e', h, h'⟩ => by rwa [finalIdle_injective h'], fun h => ⟨e, h, rfl⟩⟩
  have hp : ∀ (e : Toric.Edge L) (a : Label), (idlePart (.finalIdle e) a).x =
      Pi.single e (a.1 false) ∧ (idlePart (.finalIdle e) a).z = Pi.single e (a.2 false) :=
    fun e a => ⟨rfl, rfl⟩
  constructor
  · refine sum_eq_zero fun s _ => ?_
    by_cases hs : ∃ e, s = .finalIdle e
    · obtain ⟨e, rfl⟩ := hs
      rw [(hp _ _).1, hf]
      split_ifs <;> exact Pi.single_zero _
    · rw [h0 s fun e he => hs ⟨e, he⟩, (hz s).1]
  · funext e
    rw [Finset.sum_apply, sum_eq_single_of_mem (.finalIdle e) (mem_univ _) fun s _ hs => ?_]
    · rw [(hp _ _).2, Pi.single_eq_same, hf, F2.indicator]
      split_ifs <;> rfl
    · by_cases hs' : ∃ e, s = .finalIdle e
      · obtain ⟨e', rfl⟩ := hs'
        rw [(hp _ _).2, Pi.single_eq_of_ne fun h : e = e' =>
          hs (congrArg Slot.finalIdle h.symm)]
      · rw [h0 s fun e he => hs' ⟨e, he⟩, (hz s).2]; rfl

theorem layerOp_congr {i : ℕ} {v v' : Slot L → Coef} (h : ∀ s, stepOf s = i → v s = v' s) :
    layerOp i v = layerOp i v' := by
  refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
  split_ifs with hs
  exacts [congrArg _ (h s hs), rfl]

theorem noisyLayers_endLabels (ω : Slot L → Label) (E : Finset (Toric.Edge L)) :
    noisyLayers (basis (ω + endLabels E)) = noisyLayers (basis ω) := by
  have hlayer : ∀ i ≠ 6, layerOp i (basis (ω + endLabels E)) = layerOp i (basis ω) :=
    fun i hi => layerOp_congr fun s hs => by
      have h1 : (ω + endLabels E) s = ω s := by
        rw [Pi.add_apply, endLabels_of_step (hs ▸ hi), add_zero]
      funext a
      simp only [basis, h1]
  unfold noisyLayers
  rw [hlayer 5 (by norm_num), hlayer 4 (by norm_num), hlayer 3 (by norm_num),
    hlayer 2 (by norm_num), hlayer 1 (by norm_num), hlayer 0 (by norm_num)]

/-- `Z` errors after a round are `Z` errors at the locations at its end, up to a phase. -/
theorem phaseErrors_mul_round (ω : Slot L → Label) (E : Finset (Toric.Edge L)) (r : Anc L → F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ Pauli.toMatrix (phaseErrors E) * faultyOperator (install (roundFaults ω)) r =
      c • faultyOperator (install (roundFaults (ω + endLabels E))) r := by
  obtain ⟨hx, hz⟩ := idlePauli_parts ω
  obtain ⟨hx', hz'⟩ := idlePauli_parts (ω + endLabels E)
  obtain ⟨hx'', hz''⟩ := sum_idlePart_endLabels E
  obtain ⟨c, hc, h1⟩ := exists_phase (P := phaseErrors E * idlePauli ω)
    (Q := idlePauli (ω + endLabels E))
    (by
      rw [GenPauli.mul_x, hx, hx']
      change 0 + ∑ s, (idlePart s (ω s)).x = ∑ s, (idlePart s (ω s + endLabels E s)).x
      rw [sum_congr rfl fun s _ => (idlePart_add s (ω s) (endLabels E s)).1, sum_add_distrib, hx'',
        add_comm])
    (by
      rw [GenPauli.mul_z, hz, hz']
      change F2.indicator E + ∑ s, (idlePart s (ω s)).z = ∑ s, (idlePart s (ω s + endLabels E s)).z
      rw [sum_congr rfl fun s _ => (idlePart_add s (ω s) (endLabels E s)).2, sum_add_distrib, hz'',
        add_comm])
  refine ⟨c, hc, ?_⟩
  rw [← noisyRound_basis, ← noisyRound_basis, noisyRound, noisyRound, noisyLayers_endLabels,
    idleOp_eq, idleOp_eq, ← Matrix.mul_assoc, ← map_mul, h1, Matrix.smul_mul]

/-! ### The circuit -/

/-- **The circuit with an operator `W t` on the data qubits at the end of every round**, for the
Pauli errors `ω` at the locations and the records `rs`. -/
noncomputable def endMemory : ∀ {T : ℕ},
    (Fin T → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ) → (Fin T → Slot L → Label) →
      (Fin (T + 1) → Anc L → F2) → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ
  | 0, _, _, rs => dataOperator ((recordEquiv L).symm (rs 0))
  | _ + 1, W, ω, rs => endMemory (fun t => W t.succ) (fun t => ω t.succ) (fun t => rs t.succ) *
      (W 0 * faultyOperator (install (roundFaults (ω 0))) (rs 0))

/-- With `Z` errors at the ends of the rounds this is a circuit with Pauli errors. -/
theorem endMemory_phaseErrors : ∀ {T : ℕ} (E : Fin T → Finset (Toric.Edge L))
    (ω : Fin T → Slot L → Label) (rs : Fin (T + 1) → Anc L → F2), ∃ c : ℂ, ‖c‖ = 1 ∧
      endMemory (fun t => Pauli.toMatrix (phaseErrors (E t))) ω rs =
        c • memoryOperator (List.ofFn fun t => roundFaults (ω t + endLabels (E t))) (List.ofFn rs)
  | 0, E, ω, rs => ⟨1, norm_one, by
      rw [one_smul, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero]; rfl⟩
  | T + 1, E, ω, rs => by
      obtain ⟨c, hc, h⟩ := endMemory_phaseErrors (fun t => E t.succ) (fun t => ω t.succ)
        fun t => rs t.succ
      obtain ⟨c', hc', h'⟩ := phaseErrors_mul_round (ω 0) (E 0) (rs 0)
      refine ⟨c * c', by rw [norm_mul, hc, hc', one_mul], ?_⟩
      have e1 : List.ofFn rs = rs 0 :: List.ofFn fun t => rs t.succ := List.ofFn_succ
      have e2 : (List.ofFn fun t => roundFaults (ω t + endLabels (E t))) =
          roundFaults (ω 0 + endLabels (E 0)) ::
            List.ofFn fun t => roundFaults (ω t.succ + endLabels (E t.succ)) := List.ofFn_succ
      rw [endMemory, h, h', Matrix.smul_mul, Matrix.mul_smul, smul_smul, e1, e2]
      rfl

/-- **The average over the frames of all rounds** is an average over `Z` errors. -/
theorem sum_endMemory_frames (J : Toric.Edge L × Toric.Edge L → ℝ) :
    ∀ {T : ℕ} (ω : Fin T → Slot L → Label) (rs : Fin (T + 1) → Anc L → F2)
      (ρ : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ),
      ((Fintype.card (Toric.Edge L → F2) : ℂ)⁻¹) ^ T • ∑ η : Fin T → Toric.Edge L → F2,
        endMemory (fun t => Pauli.toMatrix (flips (η t)) * pairUnitary J *
          Pauli.toMatrix (flips (η t))) ω rs * ρ *
        (endMemory (fun t => Pauli.toMatrix (flips (η t)) * pairUnitary J *
          Pauli.toMatrix (flips (η t))) ω rs)ᴴ =
      ∑ E : Fin T → Finset (Toric.Edge L), ((∏ t, errorProb J (E t) : ℝ) : ℂ) •
        (endMemory (fun t => Pauli.toMatrix (phaseErrors (E t))) ω rs * ρ *
          (endMemory (fun t => Pauli.toMatrix (phaseErrors (E t))) ω rs)ᴴ)
  | 0, ω, rs, ρ => by
      simp only [Fintype.sum_unique, univ_eq_empty, prod_empty, pow_zero, Complex.ofReal_one]
      rfl
  | T + 1, ω, rs, ρ => by
      set n := (Fintype.card (Toric.Edge L → F2) : ℂ)⁻¹
      set F := faultyOperator (install (roundFaults (ω 0))) (rs 0)
      let A : (Toric.Edge L → F2) → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ := fun η =>
        Pauli.toMatrix (flips η) * pairUnitary J * Pauli.toMatrix (flips η)
      let Z : Finset (Toric.Edge L) → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ := fun E =>
        Pauli.toMatrix (phaseErrors E)
      let K : (Fin T → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ) →
          Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ := fun W =>
        endMemory W (fun t => ω t.succ) fun t => rs t.succ
      have hK : ∀ (W : Fin T → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ)
          (B : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ),
          (K W * (B * F)) * ρ * (K W * (B * F))ᴴ = K W * (B * (F * ρ * Fᴴ) * Bᴴ) * (K W)ᴴ :=
        fun W B => by simp only [conjTranspose_mul, Matrix.mul_assoc]
      have ih := fun ρ' => sum_endMemory_frames J (fun t => ω t.succ) (fun t => rs t.succ) ρ'
      have htw : n • ∑ η, A η * (F * ρ * Fᴴ) * (A η)ᴴ =
          ∑ E, (errorProb J E : ℂ) • (Z E * (F * ρ * Fᴴ) * (Z E)ᴴ) := twirl_pairUnitary J _
      calc _ = n • ∑ η₀, n ^ T • ∑ η : Fin T → Toric.Edge L → F2,
            K (fun t => A (η t)) * (A η₀ * (F * ρ * Fᴴ) * (A η₀)ᴴ) * (K fun t => A (η t))ᴴ := by
            rw [Fin.sum_univ_fun_cons, pow_succ', mul_smul, smul_sum (r := n ^ T)]
            exact congrArg _ (sum_congr rfl fun η₀ _ => congrArg _ (sum_congr rfl fun η _ =>
              hK _ _))
        _ = n • ∑ η₀, ∑ E : Fin T → Finset (Toric.Edge L), ((∏ t, errorProb J (E t) : ℝ) : ℂ) •
            (K (fun t => Z (E t)) * (A η₀ * (F * ρ * Fᴴ) * (A η₀)ᴴ) * (K fun t => Z (E t))ᴴ) :=
            congrArg _ (sum_congr rfl fun η₀ _ => ih _)
        _ = ∑ E : Fin T → Finset (Toric.Edge L), ((∏ t, errorProb J (E t) : ℝ) : ℂ) •
            (K (fun t => Z (E t)) * (n • ∑ η₀, A η₀ * (F * ρ * Fᴴ) * (A η₀)ᴴ) *
              (K fun t => Z (E t))ᴴ) := by
            rw [sum_comm, smul_sum]
            refine sum_congr rfl fun E _ => ?_
            rw [← smul_sum, smul_comm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
              Matrix.sum_mul]
        _ = _ := by
            rw [Fin.sum_univ_fun_cons, sum_comm]
            refine sum_congr rfl fun E _ => ?_
            rw [htw, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
            refine sum_congr rfl fun E₀ _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [← hK, mul_comm (errorProb J E₀ : ℝ), Complex.ofReal_mul]
            rfl

/-! ### The decoded state -/

variable [NeZero L]

/-- The evolution of a noise period between the bit flips `η`. -/
noncomputable def framedEvolution (J : Toric.Edge L × Toric.Edge L → ℝ) (η : Toric.Edge L → F2) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  Pauli.toMatrix (flips η) * NormedSpace.exp ((-Complex.I) • pairHamiltonian J) *
    Pauli.toMatrix (flips η)

/-- The operator of the circuit and the correction, for the operators `W t` at the ends of the
rounds, the Pauli errors `ω` and the records `rs`. -/
noncomputable def endKraus {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (W : Fin T → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ) (ω : Fin T × Slot L → Label)
    (rs : Fin (T + 1) → Anc L → F2) : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  Pauli.toMatrix (correction M ℓ T (List.ofFn rs)) * endMemory W (fun t s => ω (t, s)) rs

/-- **The decoded state** of the data qubits, averaged over the records, over independent uniform
bit flips for every round, and over the Pauli errors `ω` with the distribution `R`. At the end of
every round the data qubits have the evolution `framedEvolution J`. -/
noncomputable def frameState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (J : Toric.Edge L × Toric.Edge L → ℝ) (R : (Fin T × Slot L → Label) → ℝ)
    (ψ : (Toric.Edge L → F2) → ℂ) : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ ω, (R ω : ℂ) • ((Fintype.card (Toric.Edge L → F2) : ℂ)⁻¹) ^ T •
    ∑ η : Fin T → Toric.Edge L → F2, ∑ rs,
      endKraus M ℓ (fun t => framedEvolution J (η t)) ω rs * vecMulVec ψ (star ψ) *
        (endKraus M ℓ (fun t => framedEvolution J (η t)) ω rs)ᴴ

omit [NeZero L] in
theorem history_add_phaseLabels (ω : Fin T × Slot L → Label) (E : Fin T → Finset (Toric.Edge L)) :
    history (ω + phaseLabels E) =
      List.ofFn fun t => roundFaults ((fun s => ω (t, s)) + endLabels (E t)) := by
  refine congrArg List.ofFn (funext fun t => congrArg roundFaults (funext fun s => ?_))
  simp only [Pi.add_apply, phaseLabels, endLabels, waiting, mem_filter, mem_univ, true_and]

omit [NeZero L] in
theorem sum_frameLaw_smul (J : Toric.Edge L × Toric.Edge L → ℝ) (R : (Fin T × Slot L → Label) → ℝ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (F : (Fin T × Slot L → Label) → V) :
    ∑ ω, (frameLaw J R ω : ℂ) • F ω = ∑ ω', ∑ E : Fin T → Finset (Toric.Edge L),
      ((R ω' * ∏ t, errorProb J (E t) : ℝ) : ℂ) • F (ω' + phaseLabels E) := by
  simp only [frameLaw, Complex.ofReal_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [sum_eq_single_of_mem (ω' + phaseLabels E) (mem_univ _) fun ω _ hω => by
    rw [ite_eq_right hω.symm, Complex.ofReal_zero, zero_smul], ite_eq_left rfl]

/-- **The circuit with the Hamiltonian is the circuit with the Pauli errors `frameLaw J R`.** -/
theorem frameState_eq {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (J : Toric.Edge L × Toric.Edge L → ℝ) (R : (Fin T × Slot L → Label) → ℝ)
    (ψ : (Toric.Edge L → F2) → ℂ) :
    frameState M ℓ J R ψ = decodedState M ℓ (frameLaw J R) ψ := by
  refine (sum_congr rfl fun ω _ => ?_).trans (sum_frameLaw_smul J R _).symm
  let C : (Fin (T + 1) → Anc L → F2) → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
    fun rs => Pauli.toMatrix (correction M ℓ T (List.ofFn rs))
  have hC : ∀ rs (X ρ : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ),
      (C rs * X) * ρ * (C rs * X)ᴴ = C rs * (X * ρ * Xᴴ) * (C rs)ᴴ := fun rs X ρ => by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  -- one history
  have hone : ∀ E : Fin T → Finset (Toric.Edge L),
      historyState M ℓ T (history (ω + phaseLabels E)) ψ =
      ∑ rs, C rs * (endMemory (fun t => Pauli.toMatrix (phaseErrors (E t))) (fun t s => ω (t, s))
        rs * vecMulVec ψ (star ψ) * (endMemory (fun t => Pauli.toMatrix (phaseErrors (E t)))
          (fun t s => ω (t, s)) rs)ᴴ) * (C rs)ᴴ := fun E => by
    refine sum_congr rfl fun rs _ => ?_
    obtain ⟨c, hc, h⟩ := endMemory_phaseErrors E (fun t s => ω (t, s)) rs
    have hcc : star c * c = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
    rw [h, history_add_phaseLabels]
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, one_smul]
    exact hC rs _ _
  simp only [hone]
  rw [sum_comm]
  simp only [endKraus, framedEvolution, exp_pairHamiltonian]
  rw [sum_congr rfl fun rs _ => sum_congr rfl fun η _ => hC rs _ _, smul_sum]
  simp only [← Matrix.mul_sum, ← Matrix.sum_mul]
  have key : ∀ rs, ((Fintype.card (Toric.Edge L → F2) : ℂ)⁻¹) ^ T • (C rs *
      (∑ η : Fin T → Toric.Edge L → F2, endMemory (fun t => Pauli.toMatrix (flips (η t)) *
        pairUnitary J * Pauli.toMatrix (flips (η t))) (fun t s => ω (t, s)) rs *
          vecMulVec ψ (star ψ) * (endMemory (fun t => Pauli.toMatrix (flips (η t)) *
            pairUnitary J * Pauli.toMatrix (flips (η t))) (fun t s => ω (t, s)) rs)ᴴ) *
              (C rs)ᴴ) = ∑ E : Fin T → Finset (Toric.Edge L),
      ((∏ t, errorProb J (E t) : ℝ) : ℂ) • (C rs * (endMemory (fun t =>
        Pauli.toMatrix (phaseErrors (E t))) (fun t s => ω (t, s)) rs * vecMulVec ψ (star ψ) *
          (endMemory (fun t => Pauli.toMatrix (phaseErrors (E t))) (fun t s => ω (t, s)) rs)ᴴ) *
            (C rs)ᴴ) := fun rs => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, sum_endMemory_frames, Matrix.mul_sum,
      Matrix.sum_mul]
    exact sum_congr rfl fun E _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [sum_congr rfl fun rs _ => key rs, sum_comm, smul_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [← smul_sum, smul_smul, Complex.ofReal_mul]

/-- **A translation-invariant local memory with a long-range Hamiltonian between random frames.**
At the end of each of the `T` rounds the data qubits evolve with `exp (-i ∑ J (a, b) Z_a Z_b)`
between fresh uniform bit flips and the same bit flips. The couplings have any signs and strengths
of at most `lam (1 + d)^(-α)`, `α > 1`. Under the conditions of `random_frame_memory` the decoded
state `frameState M ℓ J R ψ` of this circuit has the same bound. -/
theorem random_frame_hamiltonian_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T q : ℕ) (α lam p A : ℝ), 0 < q → 1 < α → 0 < lam → 0 ≤ p → 0 ≤ A →
        4 ≤ (128 : ℝ) ^ ((q : ℝ) * (α - 1)) → pairRate α lam ≤ 1 →
        2 ^ (54 + 21 * q) * (Real.exp 1 * pairRate α lam + p) ≤ Real.exp (-A) →
        ∀ J : Toric.Edge L × Toric.Edge L → ℝ, (∀ a b, strength J a b ≤
          lam * (1 + (siteDist (.finalIdle a) (.finalIdle b : Slot L) : ℝ)) ^ (-α)) →
        ∀ R : (Fin T × Slot L → Label) → ℝ, (∀ ω, 0 ≤ R ω) → ∑ ω, R ω = 1 →
          (∀ S, ∑ ω with S ⊆ faulty ω, R ω ≤ p ^ #S) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
          traceDistance (vecMulVec ψ (star ψ)) (frameState M ℓ J R ψ) ≤
            (T + 1) * (L : ℝ) ^ 2 *
              Real.exp (-(A * ((L : ℝ) / 5000) ^ ((1 : ℝ) / (7 * q)) / 2)) := by
  simp only [frameState_eq]
  exact random_frame_memory hL

end LocalDecoder.Sweep.Circuit
