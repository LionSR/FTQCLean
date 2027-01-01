/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodEvents
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.HamiltonianMemory

/-!
# Hamiltonians for the gates of the syndrome extraction

* `GatePulses`: Hamiltonians for the four layers of `CNOT` gates. Every gate has its own
  Hamiltonian, on its two qubits, and all gates of a layer run at the same time during a period of
  length `1`.
* `cnotPulses`: such Hamiltonians exist. The Hamiltonian of a gate is `π (1 - CNOT) / 2`, constant
  in time.
* `GatePulses.isGatePeriod`, `GatePulses.timeOrderedExp_layer`: the conditions of
  `PeriodEvents.lean`, and the evolution of a layer without noise.
-/

open Finset Matrix PeriodHamiltonian PeriodEvents NonMarkovianModel
open scoped Kronecker Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Toric.Extraction (Anc Bits Direction Slot Wire act matchK partner step)

variable {L : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- **Hamiltonians for the four layers of gates.** `G d b t` is the Hamiltonian of the gate of the
ancilla `b` in the layer `d`. It acts on the two qubits of the gate, and its size is not bounded.
The evolution of a layer is the layer of ideal `CNOT` gates. -/
structure GatePulses (L : ℕ) where
  /-- the Hamiltonian of a gate -/
  G : Direction → Anc L → ℝ → Matrix (Bits L) (Bits L) ℂ
  isHermitian : ∀ d b t, (G d b t).IsHermitian
  continuous : ∀ d b, Continuous (G d b)
  mem : ∀ d b t, G d b t ∈
    Submodule.span ℂ (Set.range fun a => Pauli.toMatrix (wirePauli (.cnot d b) a))
  total : ∀ d, timeOrderedExp (fun t => ∑ b, G d b t) 1 = matchK L d

/-! ### The conditions for a period -/

/-- Errors at different gates of a layer commute. -/
theorem commute_cnot (d : Direction) {b b' : Anc L} (h : b ≠ b') (x y : Label) :
    Commute (Pauli.toMatrix (wirePauli (.cnot d b) x))
      (Pauli.toMatrix (wirePauli (.cnot d b') y)) := by
  have hs : ∀ (b : Anc L) (x : Label), wirePauli (.cnot d b) x ∈
      GenPauli.supportedOn ({.inl b, .inr (partner d b)} : Set (Wire L)) := by
    intro b x
    rw [GenPauli.mem_supportedOn]
    rintro (a | e) hi
    · have ha : a ≠ b := fun h => hi (by simp [h])
      exact ⟨Pi.single_eq_of_ne ha _, Pi.single_eq_of_ne ha _⟩
    · have he : e ≠ partner d b := fun h => hi (by simp [h])
      exact ⟨Pi.single_eq_of_ne he _, Pi.single_eq_of_ne he _⟩
  refine GenPauli.toMatrix_commute _ (GenPauli.commute_of_disjoint ?_ (hs b x) (hs b' y))
  rw [Set.disjoint_left]
  rintro (a | e) h1 h2
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false,
      Sum.inl.injEq] at h1 h2
    exact h (h1.symm.trans h2)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, false_or,
      Sum.inr.injEq] at h1 h2
    exact h ((partner d).injective (h1.symm.trans h2))

namespace GatePulses

variable (P : GatePulses L)

/-- The Hamiltonian of the gate at a location, which is zero at the other locations. -/
def term : Slot L → ℝ → Matrix (Bits L) (Bits L) ℂ
  | .cnot d b => P.G d b
  | _ => 0

theorem term_cases (s : Slot L) : (∃ d b, s = .cnot d b) ∨ P.term s = fun _ => 0 := by
  cases s with
  | cnot d b => exact .inl ⟨d, b, rfl⟩
  | _ => exact .inr rfl

/-- The Hamiltonians of the gates satisfy the conditions for a period. -/
theorem isGatePeriod (k : ℕ) : IsGatePeriod wirePauli (stepSet L k) P.term where
  isHermitian s _ t := by
    obtain ⟨d, b, rfl⟩ | h := P.term_cases s
    · exact P.isHermitian d b t
    · rw [h]; exact conjTranspose_zero
  continuous s _ := by
    obtain ⟨d, b, rfl⟩ | h := P.term_cases s
    · exact P.continuous d b
    · rw [h]; exact continuous_const
  mem s _ t := by
    obtain ⟨d, b, rfl⟩ | h := P.term_cases s
    · exact P.mem d b t
    · rw [h]; exact Submodule.zero_mem _
  commute s hs t s' hs' hne x := by
    obtain ⟨d, b, rfl⟩ | h := P.term_cases s
    · have h1 : layerOf d + 1 = k := (mem_filter.1 hs).2
      have h2 : stepOf s' = k := (mem_filter.1 hs').2
      have h3 : ∃ b', s' = .cnot d b' := by
        rw [← h1] at h2
        cases s' with
        | cnot d' b' =>
          refine ⟨b', ?_⟩
          rw [layerOf_injective (Fin.ext (Nat.succ_injective h2) : layerOf d' = layerOf d)]
        | _ =>
          have := (layerOf d).isLt
          simp only [stepOf] at h2
          omega
      obtain ⟨b', rfl⟩ := h3
      have hb : b ≠ b' := fun h => hne (by rw [h])
      change Commute (P.G d b t) _
      have hm := P.mem d b t
      generalize P.G d b t = M at hm ⊢
      induction hm using Submodule.span_induction with
      | mem M hM => obtain ⟨y, rfl⟩ := hM; exact commute_cnot d hb y x
      | zero => exact Commute.zero_left _
      | add M N _ _ h h' => exact h.add_left h'
      | smul c M _ h => exact h.smul_left c
    · rw [h]; exact Commute.zero_left _

variable [Nonempty E]

/-- An evolution of the qubits alone. -/
theorem timeOrderedExp_onSystem {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) :
    timeOrderedExp (fun t => H t ⊗ₖ (1 : Matrix E E ℂ)) 1 = onSystem E (timeOrderedExp H 1) := by
  let f : Matrix n n ℂ →+* Matrix (n × E) (n × E) ℂ :=
    { toFun := fun M => M ⊗ₖ (1 : Matrix E E ℂ)
      map_one' := one_kronecker_one
      map_mul' := fun M N => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := zero_kronecker _
      map_add' := fun M N => add_kronecker _ _ _ }
  have hf : Continuous f := continuous_matrix fun i j =>
    (continuous_id.matrix_elem i.1 j.1).mul continuous_const
  refine tendsto_nhds_unique (tendsto_riemann zero_le_one (hf.comp hH).continuousOn)
    (((hf.tendsto _).comp (tendsto_riemann zero_le_one hH.continuousOn)).congr fun N => ?_)
  have h1 : ∀ (g : ℕ → Matrix n n ℂ) (N : ℕ), f (tprod g N) = tprod (fun k => f (g k)) N := by
    intro g N
    induction N with
    | zero => exact map_one f
    | succ N ih => rw [tprod_succ, tprod_succ, map_mul, ih]
  rw [Function.comp_apply, riemann, riemann, h1]
  refine tprod_congr fun k _ => ?_
  unfold stepExp
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [NormedSpace.map_exp f hf]
  exact congrArg _ (smul_kronecker _ _ _)

/-- The layer `d` without noise. -/
theorem timeOrderedExp_layer (d : Direction) :
    timeOrderedExp (gateHamiltonian E (stepSet L (layerOf d + 1)) P.term) 1 =
      onSystem E (matchK L d) := by
  classical
  have h1 : stepSet L (layerOf d + 1) = univ.image fun b => (.cnot d b : Slot L) := by
    ext s
    rw [stepSet, mem_filter, slots_toFinset, mem_image]
    constructor
    · rintro ⟨-, h2⟩
      cases s with
      | cnot d' b' =>
        refine ⟨b', mem_univ _, ?_⟩
        rw [layerOf_injective (Fin.ext (Nat.succ_injective h2) : layerOf d' = layerOf d)]
      | _ =>
        have := (layerOf d).isLt
        simp only [stepOf] at h2
        omega
    · rintro ⟨b, -, rfl⟩
      exact ⟨mem_univ _, rfl⟩
  rw [← P.total d, ← timeOrderedExp_onSystem (continuous_finsetSum _ fun b _ => P.continuous d b)]
  refine congrArg (fun H => timeOrderedExp H 1) (funext fun t => ?_)
  unfold gateHamiltonian
  rw [h1, sum_image fun a _ b _ h => by simpa using h]
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, sum_mul]
  rfl

/-- There are no gates in the other periods. -/
theorem timeOrderedExp_noGate {k : ℕ} (hk : k = 0 ∨ k = 5) :
    timeOrderedExp (gateHamiltonian E (stepSet L k) P.term) 1 = 1 := by
  have h : gateHamiltonian E (stepSet L k) P.term = fun _ => 0 := by
    funext t
    refine sum_eq_zero fun s hs => ?_
    have h2 : stepOf s = k := (mem_filter.1 hs).2
    cases s with
    | cnot d b =>
      have := (layerOf d).isLt
      simp only [stepOf] at h2
      omega
    | _ => exact zero_kronecker _
  rw [h, timeOrderedExp_const _ zero_le_one]
  simp [stepExp]

end GatePulses

/-! ### Constant Hamiltonians for the gates -/

section Pulse

/-- The control of a gate: the ancilla of a star, or the data qubit for a face. -/
def control (d : Direction) : Anc L → Wire L
  | .inl v => .inl (.inl v)
  | .inr u => .inr (partner d (.inr u))

/-- The target of a gate. -/
def target (d : Direction) : Anc L → Wire L
  | .inl v => .inr (partner d (.inl v))
  | .inr u => .inl (.inr u)

theorem control_ne_target (d : Direction) (b b' : Anc L) : control d b ≠ target d b' := by
  rcases b with v | u <;> rcases b' with v' | u' <;> simp [control, target]

/-- The gates of the ancillas in `s`, on bit strings. -/
def shift (d : Direction) (s : Finset (Anc L)) (x : Bits L) : Bits L :=
  x + ∑ b ∈ s, Pi.single (target d b) (x (control d b))

theorem shift_control (d : Direction) (s : Finset (Anc L)) (x : Bits L) (b : Anc L) :
    shift d s x (control d b) = x (control d b) := by
  rw [shift, Pi.add_apply, Finset.sum_apply, sum_eq_zero fun b' _ =>
    Pi.single_eq_of_ne (control_ne_target d b b') _, add_zero]

theorem shift_univ (d : Direction) (x : Bits L) : shift d univ x = step d x := by
  rw [← Toric.Extraction.act_x]
  funext w
  rw [shift, Pi.add_apply, Finset.sum_apply]
  rcases w with (v | u) | e
  · rw [sum_eq_zero fun b _ => by rcases b with b | b <;> simp [target]]
    simp [act, Toric.Extraction.Sector.spreads]
  · rw [sum_eq_single_of_mem (.inr u) (mem_univ _) fun b _ hb => by
      rcases b with b | b
      · simp [target]
      · exact Pi.single_eq_of_ne (fun h => hb (by simpa [target] using h.symm)) _]
    simp [act, Toric.Extraction.Sector.spreads, target, control]
  · obtain ⟨a, rfl⟩ := (partner d).surjective e
    rcases a with v | u
    · rw [sum_eq_single_of_mem (.inl v) (mem_univ _) fun b _ hb => by
        rcases b with b | b
        · exact Pi.single_eq_of_ne (fun h => hb (by simpa [target] using h.symm)) _
        · simp [target]]
      simp [act, Toric.Extraction.Sector.spreads, target, control]
    · rw [sum_eq_zero fun b _ => by rcases b with b | b <;> simp [target]]
      simp [act, Toric.Extraction.Sector.spreads]

/-- The matrix of a map of bit strings. -/
def mapMatrix (f : Bits L → Bits L) : Matrix (Bits L) (Bits L) ℂ :=
  Matrix.of fun y x => if y = f x then 1 else 0

theorem mapMatrix_mul (f g : Bits L → Bits L) :
    mapMatrix f * mapMatrix g = mapMatrix (f ∘ g) := by
  ext y x
  rw [Matrix.mul_apply, sum_eq_single_of_mem (g x) (mem_univ _) fun z _ hz => by
    simp [mapMatrix, hz]]
  simp [mapMatrix]

theorem mapMatrix_shift_mul (d : Direction) {b : Anc L} {s : Finset (Anc L)} (hb : b ∉ s) :
    mapMatrix (shift d {b}) * mapMatrix (shift d s) = mapMatrix (shift d (insert b s)) := by
  rw [mapMatrix_mul]
  congr 1
  funext x
  rw [Function.comp_apply]
  conv_lhs => rw [shift, sum_singleton, shift_control, shift]
  rw [shift, sum_insert hb]
  abel

theorem mapMatrix_shift_sq (d : Direction) (b : Anc L) :
    mapMatrix (shift d {b}) * mapMatrix (shift d {b}) = 1 := by
  rw [mapMatrix_mul]
  have h : shift d {b} ∘ shift d {b} = (id : Bits L → Bits L) := by
    funext x
    rw [Function.comp_apply]
    conv_lhs => rw [shift, sum_singleton, shift_control, shift, sum_singleton]
    rw [add_assoc, F2.vec_add_self, add_zero]; rfl
  rw [h]
  ext y x
  simp [mapMatrix, Matrix.one_apply]

/-- The exponential of a multiple of a projection. -/
theorem exp_smul_of_idempotent {A : Type*} [CStarAlgebra A] {p : A} (hp : p * p = p) (c : ℂ) :
    NormedSpace.exp (c • p) = 1 + (Complex.exp c - 1) • p := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const p
  have h2 : HasSum (fun n : ℕ => if n = 0 then 1 - p else 0) (1 - p) := hasSum_ite_eq 0 _
  have h3 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • p)
  have hpow : ∀ n : ℕ, p ^ (n + 1) = p := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]
    | succ n ih => rw [pow_succ, ih, hp]
  refine (h3.unique ((h1.add h2).congr_fun fun n => ?_)).trans ?_
  · rcases n with - | n
    · simp
    · rw [smul_pow, hpow]
      simp [smul_smul]
  · rw [← Complex.exp_eq_exp_ℂ, sub_smul, one_smul]
    abel

/-- The Hamiltonian of a gate: `π (1 - CNOT) / 2`. -/
noncomputable def cnotHamiltonian (d : Direction) (b : Anc L) : Matrix (Bits L) (Bits L) ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) • (1 - mapMatrix (shift d {b}))

theorem stepExp_cnotHamiltonian (d : Direction) (b : Anc L) :
    stepExp (cnotHamiltonian d b) 1 = mapMatrix (shift d {b}) := by
  set X := mapMatrix (shift d {b}) with hX
  have hsq : X * X = 1 := mapMatrix_shift_sq d b
  have hp : ((2 : ℂ)⁻¹ • (1 - X)) * ((2 : ℂ)⁻¹ • (1 - X)) = (2 : ℂ)⁻¹ • (1 - X) := by
    rw [smul_mul_smul_comm, show (1 - X) * (1 - X) = (2 : ℂ) • (1 - X) by
      rw [two_smul, sub_mul, mul_sub, mul_sub, hsq, one_mul, one_mul, mul_one]; abel, smul_smul]
    norm_num
  have h1 : (-((1 : ℝ) : ℂ) * Complex.I) • cnotHamiltonian d b =
      (-(Real.pi * Complex.I)) • ((2 : ℂ)⁻¹ • (1 - X)) := by
    rw [cnotHamiltonian, smul_smul, smul_smul]
    congr 1
    push_cast; ring
  rw [stepExp, h1, exp_smul_of_idempotent hp, Complex.exp_neg, Complex.exp_pi_mul_I, smul_smul]
  norm_num

/-- The error with `X^x` at the target and `Z^z` at the control. -/
def cnotLabel (b : Anc L) (x z : F2) : Label :=
  match b with
  | .inl _ => (Pi.single true x, Pi.single false z)
  | .inr _ => (Pi.single false x, Pi.single true z)

theorem wirePauli_cnotLabel (d : Direction) (b : Anc L) (x z : F2) :
    wirePauli (.cnot d b) (cnotLabel b x z) =
      ⟨Pi.single (target d b) x, Pi.single (control d b) z, 0⟩ := by
  rcases b with v | u <;> refine GenPauli.ext ?_ ?_ rfl <;> funext w <;>
    rcases w with w | w <;> simp [wirePauli, cnotLabel, target, control, Pi.single_apply]

/-- `CNOT = (1 + Z_c + X_t - X_t Z_c) / 2`. -/
theorem mapMatrix_shift_eq (d : Direction) (b : Anc L) :
    mapMatrix (shift d {b}) = (2 : ℂ)⁻¹ •
      (Pauli.toMatrix (wirePauli (.cnot d b) (cnotLabel b 0 0)) +
        Pauli.toMatrix (wirePauli (.cnot d b) (cnotLabel b 0 1)) +
        Pauli.toMatrix (wirePauli (.cnot d b) (cnotLabel b 1 0)) -
        Pauli.toMatrix (wirePauli (.cnot d b) (cnotLabel b 1 1))) := by
  ext y x
  simp only [wirePauli_cnotLabel, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Pauli.toMatrix_apply, single_dotProduct, mapMatrix, shift, sum_singleton, Matrix.of_apply]
  rcases F2.eq_zero_or_eq_one (x (control d b)) with h | h <;> rw [h] <;>
    split_ifs <;> norm_num [show (1 : F2).val = 1 from rfl, show (0 : F2).val = 0 from rfl]

/-- The Hamiltonian of a gate acts on its two qubits. -/
theorem cnotHamiltonian_mem (d : Direction) (b : Anc L) : cnotHamiltonian d b ∈
    Submodule.span ℂ (Set.range fun a => Pauli.toMatrix (wirePauli (.cnot d b) a)) := by
  have h : ∀ a, Pauli.toMatrix (wirePauli (.cnot d b) a) ∈
      Submodule.span ℂ (Set.range fun a => Pauli.toMatrix (wirePauli (.cnot d b) a)) := fun a =>
    Submodule.subset_span ⟨a, rfl⟩
  have h1 := h 0
  rw [isLabelling_wirePauli.zero, map_one] at h1
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 ?_)
  rw [mapMatrix_shift_eq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (h _) (h _)) (h _)) (h _))

theorem commute_shift (d : Direction) (b b' : Anc L) :
    Commute (mapMatrix (shift d {b})) (mapMatrix (shift d {b'})) := by
  rcases eq_or_ne b b' with rfl | hne
  · exact Commute.refl _
  · change _ * _ = _ * _
    rw [mapMatrix_shift_mul d (by simpa using hne), mapMatrix_shift_mul d (by simpa using hne.symm)]
    exact congrArg (fun s => mapMatrix (shift d s)) (pair_comm b b')

theorem commute_cnotHamiltonian (d : Direction) (b b' : Anc L) :
    Commute (cnotHamiltonian d b) (cnotHamiltonian d b') :=
  (((Commute.one_left _).sub_left
    ((Commute.one_right _).sub_right (commute_shift d b b'))).smul_left _).smul_right _

/-- The evolution with the Hamiltonians of the gates in `s`. -/
theorem stepExp_sum_cnotHamiltonian (d : Direction) (s : Finset (Anc L)) :
    stepExp (∑ b ∈ s, cnotHamiltonian d b) 1 = mapMatrix (shift d s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, stepExp, smul_zero, NormedSpace.exp_zero]
    ext y x
    simp [mapMatrix, shift, Matrix.one_apply]
  | insert b s hb ih =>
    let _ : NormedAlgebra ℚ (Matrix (Bits L) (Bits L) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [sum_insert hb, stepExp, smul_add, NormedSpace.exp_add_of_commute
      (((Commute.sum_right _ _ _ fun b' _ => commute_cnotHamiltonian d b b').smul_left
        _).smul_right _)]
    change stepExp _ 1 * stepExp _ 1 = _
    rw [ih, stepExp_cnotHamiltonian, mapMatrix_shift_mul d hb]

theorem isHermitian_mapMatrix (d : Direction) (b : Anc L) :
    (mapMatrix (shift d {b})).IsHermitian := by
  have hinv : ∀ x : Bits L, shift d {b} (shift d {b} x) = x := fun x => by
    conv_lhs => rw [shift, sum_singleton, shift_control, shift, sum_singleton]
    rw [add_assoc, F2.vec_add_self, add_zero]
  ext y x
  have h : x = shift d {b} y ↔ y = shift d {b} x :=
    ⟨fun h => by rw [h, hinv], fun h => by rw [h, hinv]⟩
  simp only [conjTranspose_apply, mapMatrix, Matrix.of_apply, h]
  split_ifs <;> simp

/-- **The Hamiltonians `π (1 - CNOT) / 2`** make the four layers of gates. -/
noncomputable def cnotPulses (L : ℕ) : GatePulses L where
  G d b _ := cnotHamiltonian d b
  isHermitian d b _ := by
    unfold cnotHamiltonian IsHermitian
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, isHermitian_mapMatrix d b]
    congr 1
  continuous _ _ := continuous_const
  mem d b _ := cnotHamiltonian_mem d b
  total d := by
    rw [timeOrderedExp_const _ zero_le_one, stepExp_sum_cnotHamiltonian]
    ext y x
    rw [matchK_apply, ← shift_univ, mapMatrix, Matrix.of_apply]

end Pulse

end LocalDecoder.Sweep.Circuit
