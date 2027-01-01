/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.KickPairPeriods

/-!
# Dephasing periods: kicks and Ising couplings as Hamiltonian periods

For pure dephasing each location `s` couples through the operator `Z_s := P(s, z)`, the Pauli
operator of the label `zLabel` (`Z` on the first qubit of the location). These operators are
diagonal, with the signs `zsign s b = ±1` (`toMatrix_zLabel`). For a classical field `φ` and Ising
couplings `J`, a period is the kicks `exp(-i ∑ φ_s Z_s)` and the Ising unitary
`exp(-i ∑_{s ≠ s'} J_{ss'} Z_s Z_{s'})`; here it is written as a `KickPairRound` period: first the
kicks at the forced slots, then the Ising couplings and the other kicks. Since all the terms are
diagonal, the period is the diagonal matrix of the phases (`dephasingU_eq`).

* `toMatrix_zLabel`: the coupling operators are diagonal with the signs `zsign`.
* `isPairPeriod_ising`, `isPeriod_kicks`: the Ising couplings and the kicks satisfy the conditions
  of `KickPairRound` (fault spans, norms, self-adjointness).
* `dephasingRound`: the `KickPairRound` of one round, with no noise in the last period; by
  `KickPairRound.exists_forcedPeriodNoise` it gives a `ForcedPeriodNoise`.
* `timeOrderedExp_diagonal`: the evolution of a constant diagonal Hamiltonian is the diagonal of
  the phases.

* `dephasingU_eq`, `dephasingD_eq`: the operators of `dephasingRound` are the diagonal matrices of
  the phases `e^{-i dephasingPhase}` and `1`. They are used in `DephasingBathMemory.lean` in place
  of the hypothesis on `N` in `commuting_bath_memory`.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies PeriodAmplitudes NonMarkovianModel
  PeriodHamiltonian PeriodEvents
open scoped Kronecker Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot Wire dataPauli)

variable {L : ℕ}

/-- The label of `Z` on the first qubit of a location. -/
def zLabel : Label := (0, Pi.single false 1)

theorem wirePauli_zLabel (s : Slot L) :
    (wirePauli s zLabel).x = 0 ∧ (wirePauli s zLabel).phase = 0 := by
  rcases s with w | ⟨d, b⟩ | b | e | e <;>
    refine ⟨?_, rfl⟩ <;> funext v <;> simp [wirePauli, zLabel, flipPauli]

/-- The sign of the coupling operator of `s` on the basis state `b`. -/
noncomputable def zsign (s : Slot L) (b : Bits L) : ℝ := (-1) ^ ((wirePauli s zLabel).z ⬝ᵥ b).val

theorem toMatrix_zLabel (s : Slot L) :
    Pauli.toMatrix (wirePauli s zLabel) = diagonal fun b => (zsign s b : ℂ) := by
  ext t u
  obtain ⟨hx, hp⟩ := wirePauli_zLabel s
  rw [Pauli.toMatrix_apply, hx, hp, add_zero, diagonal_apply]
  split_ifs with h
  · subst h; simp [zsign]
  · rfl

theorem zsign_sq (s : Slot L) (b : Bits L) : zsign s b ^ 2 = 1 := by
  rw [zsign, ← pow_mul, mul_comm, pow_mul]; norm_num

theorem abs_zsign (s : Slot L) (b : Bits L) : |zsign s b| = 1 :=
  (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, zsign_sq])

/-- The coupling operator of `s`, on qubits and a trivial environment. -/
noncomputable def zop (s : Slot L) : Matrix (Bits L × Unit) (Bits L × Unit) ℂ :=
  diagonal fun q => (zsign s q.1 : ℂ)

theorem onSystem_zLabel (s : Slot L) :
    onSystem Unit (Pauli.toMatrix (wirePauli s zLabel)) = zop s := by
  rw [toMatrix_zLabel]
  ext ⟨b, u⟩ ⟨b', u'⟩
  simp [zop, kroneckerMap_apply, diagonal_apply, Prod.ext_iff]

/-- A diagonal matrix with real entries of modulus at most `c` has norm at most `c`. -/
theorem norm_diagonal_real_le {n : Type} [Fintype n] [DecidableEq n] {v : n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ i, |v i| ≤ c) : ‖(diagonal fun i => (v i : ℂ))‖ ≤ c := by
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hv i

theorem isHermitian_diagonal_real {n : Type} [DecidableEq n] (v : n → ℝ) :
    (diagonal fun i => (v i : ℂ)).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)

theorem listPauli_single {S X ι : Type} [DecidableEq S] [AddCommGroup X] [Fintype ι]
    {P : S → X → Pauli ι} (hP : IsLabelling P) {q : S → Prop} [DecidablePred q] :
    ∀ {ls : List S}, ls.Nodup → ∀ {s : S}, s ∈ ls → q s → ∀ a : X,
      listPauli P q ls (Pi.single s a : S → X) = P s a
  | [], _, _, h, _, _ => absurd h (List.not_mem_nil)
  | s' :: ls, hl, s, hs, hq, a => by
    obtain ⟨hs', hl'⟩ := List.nodup_cons.1 hl
    unfold listPauli at *
    simp only [List.map_cons, List.prod_cons]
    by_cases h : s' = s
    · subst h
      have h1 : (ls.map fun s'' =>
          if q s'' then P s'' ((Pi.single s' a : S → X) s'') else 1).prod = 1 :=
        List.prod_eq_one fun x hx => by
          obtain ⟨s'', hs'', rfl⟩ := List.mem_map.1 hx
          have hne : s'' ≠ s' := fun e => hs' (e ▸ hs'')
          split_ifs
          · rw [Pi.single_eq_of_ne hne, hP.zero]
          · rfl
      rw [h1, mul_one, ite_eq_left hq, Pi.single_eq_same]
    · have h2 := listPauli_single hP hl' (List.mem_of_ne_of_mem (Ne.symm h) hs) hq a
      unfold listPauli at h2
      rw [h2]
      split_ifs
      · rw [Pi.single_eq_of_ne h, hP.zero, one_mul]
      · rw [one_mul]

theorem zop_mem_faultSpan {k : ℕ} {s : Slot L} (hs : stepOf s = k) :
    zop s ∈ faultSpan Unit (layerOp k) {s} := by
  have h := mem_faultSpan (E := Unit) (f := layerOp k) (Φ := {s})
    (ω := (Pi.single s zLabel : Slot L → Label)) (fun s' hs' => Pi.single_eq_of_ne
      (fun e => hs' (mem_singleton.2 e)) _) 1
  have e : layerOp k (basis (Pi.single s zLabel)) = Pauli.toMatrix (wirePauli s zLabel) := by
    change listOp wirePauli (fun s => stepOf s = k) (slots L) _ = _
    rw [listOp_basis, listPauli_single isLabelling_wirePauli slots_nodup
      (by rw [← List.mem_toFinset, slots_toFinset]; exact mem_univ _) hs]
  rw [e] at h
  rw [← onSystem_zLabel]
  exact h

theorem zop_mul_mem_faultSpan {k : ℕ} {s s' : Slot L} (hs : stepOf s = k)
    (hs' : stepOf s' = k) :
    zop s * zop s' ∈ faultSpan Unit (layerOp k) {s, s'} := by
  have e : ∀ s'' : Slot L, stepOf s'' = k →
      layerOp k (basis (Pi.single s'' zLabel)) = Pauli.toMatrix (wirePauli s'' zLabel) := by
    intro s'' h''
    change listOp wirePauli (fun s => stepOf s = k) (slots L) _ = _
    rw [listOp_basis, listPauli_single isLabelling_wirePauli slots_nodup
      (by rw [← List.mem_toFinset, slots_toFinset]; exact mem_univ _) h'']
  obtain ⟨c, hc⟩ := listOp_mul (P := wirePauli) (q := fun s => stepOf s = k) (ls := slots L)
    isLabelling_wirePauli (Pi.single s zLabel) (Pi.single s' zLabel)
  have h3 : zop s * zop s' = (layerOp k (basis (Pi.single s zLabel)) *
      layerOp k (basis (Pi.single s' zLabel))) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [← onSystem_zLabel, ← onSystem_zLabel, e s hs, e s' hs', ← mul_kronecker_mul,
      Matrix.one_mul]
  rw [h3]
  change (listOp wirePauli (fun s => stepOf s = k) (slots L) (basis (Pi.single s zLabel)) *
    listOp wirePauli (fun s => stepOf s = k) (slots L) (basis (Pi.single s' zLabel))) ⊗ₖ
      (1 : Matrix Unit Unit ℂ) ∈ _
  rw [hc, smul_kronecker]
  refine Submodule.smul_mem _ c (mem_faultSpan (fun s'' h'' => ?_) 1)
  have h1 : s'' ≠ s := fun e => h'' (by simp [e])
  have h2 : s'' ≠ s' := fun e => h'' (by simp [e])
  rw [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]

/-- The Ising couplings and the kicks at the slots outside `F`, as interactions of pairs. -/
noncomputable def isingTerm (φ : Slot L → ℝ) (J : Slot L → Slot L → ℝ) (F : Finset (Slot L))
    (s s' : Slot L) (_ : ℝ) : Matrix (Bits L × Unit) (Bits L × Unit) ℂ :=
  diagonal fun q => ((if s = s' then (if s ∈ F ∨ 6 ≤ stepOf s then 0 else φ s * zsign s q.1)
    else J s s' * zsign s q.1 * zsign s' q.1 : ℝ) : ℂ)

/-- The strengths of the pairs. -/
noncomputable def isingBound (φ : Slot L → ℝ) (J : Slot L → Slot L → ℝ) (F : Finset (Slot L))
    (s s' : Slot L) : ℝ :=
  if s = s' then (if s ∈ F ∨ 6 ≤ stepOf s then 0 else |φ s|) else |J s s'|

theorem isPairPeriod_ising (φ : Slot L → ℝ) (J : Slot L → Slot L → ℝ) (F : Finset (Slot L))
    (k : ℕ) : IsPairPeriod (layerOp k) (stepSet L k) (fun _ => (0 : Matrix Unit Unit ℂ))
      (isingTerm φ J F) (isingBound φ J F) where
  isHermitian_bath _ := isHermitian_zero
  continuous_bath := continuous_const
  isHermitian_term _ _ _ _ _ := isHermitian_diagonal_real _
  continuous_term _ _ _ _ := continuous_const
  mem_term s hs s' hs' _ := by
    have hk := (mem_filter.1 hs).2
    have hk' := (mem_filter.1 hs').2
    by_cases h : s = s'
    · subst h
      have e : isingTerm φ J F s s 0 =
          ((if s ∈ F ∨ 6 ≤ stepOf s then 0 else φ s : ℝ) : ℂ) • zop s := by
        rw [isingTerm, zop, ← diagonal_smul]
        congr 1
        funext q
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring
      rw [show ({s, s} : Finset (Slot L)) = {s} by simp]
      exact e ▸ Submodule.smul_mem _ _ (zop_mem_faultSpan hk)
    · have e : isingTerm φ J F s s' 0 = ((J s s' : ℝ) : ℂ) • (zop s * zop s') := by
        rw [isingTerm, zop, zop, diagonal_mul_diagonal, ← diagonal_smul]
        congr 1
        funext q
        simp only [Pi.smul_apply, smul_eq_mul, h, ↓reduceIte]
        push_cast
        ring
      exact e ▸ Submodule.smul_mem _ _ (zop_mul_mem_faultSpan hk hk')
  norm_term_le s _ s' _ _ _ := by
    unfold isingTerm isingBound
    refine norm_diagonal_real_le (by split_ifs <;> simp [abs_nonneg]) fun q => ?_
    split_ifs <;> simp [abs_mul, abs_zsign]

/-- The kicks at the locations of the periods `k < 6`: the coefficient of the label `zLabel`. -/
noncomputable def kickCoef (φ : Slot L → ℝ) (s : Slot L) (_ : ℝ) (a : Label) :
    Matrix Unit Unit ℂ :=
  if a = zLabel ∧ stepOf s < 6 then ((φ s : ℝ) : ℂ) • 1 else 0

theorem term_kickCoef_wire (φ : Slot L → ℝ) (s : Slot L) (t : ℝ) :
    term wirePauli (kickCoef φ) s t =
      diagonal fun q => (((if stepOf s < 6 then φ s else 0) * zsign s q.1 : ℝ) : ℂ) := by
  unfold term kickCoef
  rw [sum_eq_single zLabel (fun a _ ha => by simp [ha]) (by simp)]
  by_cases h : stepOf s < 6
  · simp only [h, and_self, ↓reduceIte, kronecker_smul]
    rw [show Pauli.toMatrix (wirePauli s zLabel) ⊗ₖ (1 : Matrix Unit Unit ℂ) = zop s from
      onSystem_zLabel s, zop, ← diagonal_smul]
    congr 1; funext q; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [h, and_false, ↓reduceIte, kronecker_zero]
    ext q q'; simp [diagonal_apply]

theorem term_kickCoef_data (φ : Slot L → ℝ) {s : Slot L} (hs : stepOf s = 6) (t : ℝ) :
    term slotData (kickCoef φ) s t = 0 := by
  unfold term kickCoef
  refine sum_eq_zero fun a _ => ?_
  simp [hs]

theorem isPeriod_kicks (φ : Slot L → ℝ) (A : Finset (Slot L)) :
    IsPeriod wirePauli A (fun _ => (0 : Matrix Unit Unit ℂ)) (kickCoef φ) (∑ s, |φ s|) where
  nonneg := sum_nonneg fun _ _ => abs_nonneg _
  isHermitian_bath _ := isHermitian_zero
  continuous_bath := continuous_const
  isHermitian_term s _ t := by rw [term_kickCoef_wire]; exact isHermitian_diagonal_real _
  continuous_term _ _ _ := continuous_const
  norm_term_le s _ t _ := by
    rw [term_kickCoef_wire]
    refine norm_diagonal_real_le (sum_nonneg fun _ _ => abs_nonneg _) fun q => ?_
    rw [abs_mul, abs_zsign, mul_one]
    refine le_trans ?_ (single_le_sum (fun s _ => abs_nonneg (φ s)) (mem_univ s))
    split_ifs <;> simp

theorem isPeriod_kicks_data (φ : Slot L → ℝ) (A : Finset (Slot L))
    (hA : ∀ s ∈ A, stepOf s = 6) :
    IsPeriod slotData A (fun _ => (0 : Matrix Unit Unit ℂ)) (kickCoef φ) (∑ s, |φ s|) where
  nonneg := sum_nonneg fun _ _ => abs_nonneg _
  isHermitian_bath _ := isHermitian_zero
  continuous_bath := continuous_const
  isHermitian_term s hs t := by rw [term_kickCoef_data φ (hA s hs)]; exact isHermitian_zero
  continuous_term _ _ _ := continuous_const
  norm_term_le s hs t _ := by
    rw [term_kickCoef_data φ (hA s hs), norm_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _

theorem sum_diagonal {ι n : Type} [DecidableEq n] (A : Finset ι) (v : ι → n → ℂ) :
    ∑ i ∈ A, diagonal (v i) = diagonal fun q => ∑ i ∈ A, v i q := by
  rw [← Finset.sum_fn]; exact (map_sum (diagonalAddMonoidHom n ℂ) v A).symm

theorem timeOrderedExp_diagonal {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (v : n → ℝ) :
    timeOrderedExp (fun _ => diagonal fun q => (v q : ℂ)) 1 =
      diagonal fun q => Complex.exp (-Complex.I * v q) := by
  rw [timeOrderedExp_const _ zero_le_one, stepExp, Complex.ofReal_one, ← diagonal_smul,
    Matrix.exp_diagonal]
  congr 1; funext q; rw [Pi.exp_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]; ring_nf

theorem isPairPeriod_zero (g : Slot L → Slot L → ℝ) (hg : ∀ s s', 0 ≤ g s s') :
    IsPairPeriod idleOp (stepSet L 6) (fun _ => (0 : Matrix Unit Unit ℂ))
      (fun _ _ _ => 0) g where
  isHermitian_bath _ := isHermitian_zero
  continuous_bath := continuous_const
  isHermitian_term _ _ _ _ _ := isHermitian_zero
  continuous_term _ _ _ _ := continuous_const
  mem_term _ _ _ _ _ := Submodule.zero_mem _
  norm_term_le s _ s' _ _ _ := by rw [norm_zero]; exact hg s s'

/-- **The round of pure dephasing**: kicks of the field `φ`, Ising couplings `J`, forced slots
`F`, and no noise in the last period. -/
noncomputable def dephasingRound (φ : Slot L → ℝ) (J : Slot L → Slot L → ℝ)
    (F : Finset (Slot L)) : KickPairRound L Unit (isingBound φ J F) F where
  HF _ _ := 0
  hF := kickCoef φ
  ηF _ := ∑ s, |φ s|
  P := ⟨fun _ _ => 0, isingTerm φ J F, fun _ _ _ => 0, fun k _ => isPairPeriod_ising φ J F k,
    isPairPeriod_zero _ fun s s' => by unfold isingBound; split_ifs <;> simp [abs_nonneg]⟩
  periodF _ _ := isPeriod_kicks φ _
  dataF := isPeriod_kicks_data φ _ fun s hs => (mem_filter.1 hs).2.1

/-- The phase of the round on the basis state `b` in the period `k`. -/
noncomputable def dephasingPhase (φ : Slot L → ℝ) (J : Slot L → Slot L → ℝ) (k : ℕ)
    (b : Bits L) : ℝ :=
  ∑ s ∈ stepSet L k, (if k < 6 then φ s else 0) * zsign s b +
    ∑ s ∈ stepSet L k, ∑ s' ∈ stepSet L k, (if s = s' then 0 else J s s' * zsign s b * zsign s' b)

/-- **The operators of the dephasing round are diagonal**: the phases `exp(-i ∑ φ_s z_s -
i ∑_{s ≠ s'} J_{ss'} z_s z_{s'})`. -/
theorem dephasingU_eq (φ : Slot L → ℝ) (J : Slot L → Slot L → ℝ) (F : Finset (Slot L))
    (k : ℕ) : (dephasingRound φ J F).U k =
      diagonal fun q => Complex.exp (-Complex.I * dephasingPhase φ J k q.1) := by
  have hF : (fun t => hamiltonian wirePauli (periodPart L k (· ∈ F))
      (fun _ => (0 : Matrix Unit Unit ℂ)) (kickCoef φ) t) = fun _ => diagonal fun q =>
        ((∑ s ∈ periodPart L k (· ∈ F), (if stepOf s < 6 then φ s else 0) * zsign s q.1 : ℝ) :
          ℂ) := by
    funext t
    simp only [hamiltonian, kronecker_zero, zero_add, term_kickCoef_wire, sum_diagonal,
      Complex.ofReal_sum]
  have hP : (fun t => pairHamiltonian (Wire L) (stepSet L k) (fun _ => (0 : Matrix Unit Unit ℂ))
      (isingTerm φ J F) t) = fun _ => diagonal fun q =>
        ((∑ s ∈ stepSet L k, ∑ s' ∈ stepSet L k, (if s = s' then (if s ∈ F ∨ 6 ≤ stepOf s
            then 0 else
          φ s * zsign s q.1) else J s s' * zsign s q.1 * zsign s' q.1) : ℝ) : ℂ) := by
    funext t
    simp only [pairHamiltonian, kronecker_zero, zero_add, isingTerm, sum_diagonal,
      Complex.ofReal_sum]
  change timeOrderedExp (fun t => hamiltonian wirePauli (periodPart L k (· ∈ F))
      (fun _ => (0 : Matrix Unit Unit ℂ)) (kickCoef φ) t) 1 *
    timeOrderedExp (fun t => pairHamiltonian (Wire L) (stepSet L k)
      (fun _ => (0 : Matrix Unit Unit ℂ)) (isingTerm φ J F) t) 1 = _
  rw [hF, hP, timeOrderedExp_diagonal, timeOrderedExp_diagonal, diagonal_mul_diagonal]
  congr 1
  funext q
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 3
  have e1 : periodPart L k (· ∈ F) = (stepSet L k).filter (· ∈ F) := by
    ext s; simp only [periodPart, stepSet, mem_filter]; tauto
  have e2 : ∀ s ∈ stepSet L k, (if stepOf s < 6 then φ s else 0) =
      (if k < 6 then φ s else 0) := fun s hs => by rw [(mem_filter.1 hs).2]
  rw [e1, sum_filter, dephasingPhase]
  simp only [ite_mul, zero_mul]
  have e3 : ∀ s ∈ stepSet L k, ∑ s' ∈ stepSet L k, (if s = s' then (if s ∈ F ∨ 6 ≤ stepOf s
      then 0 else
      φ s * zsign s q.1) else J s s' * zsign s q.1 * zsign s' q.1) =
      (if s ∈ F ∨ 6 ≤ stepOf s then 0 else φ s * zsign s q.1) +
        ∑ s' ∈ stepSet L k, (if s = s' then 0 else J s s' * zsign s q.1 * zsign s' q.1) :=
    fun s hs => by
      have h1 := sum_ite_eq (stepSet L k) s (fun _ => if s ∈ F ∨ 6 ≤ stepOf s then 0
          else φ s * zsign s q.1)
      rw [ite_eq_left hs] at h1
      rw [← h1, ← sum_add_distrib]
      exact sum_congr rfl fun s' _ => by split_ifs <;> simp_all
  rw [sum_congr rfl e3, sum_add_distrib, ← add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hk : stepOf s = k := (mem_filter.1 hs).2
  by_cases h6 : k < 6 <;> by_cases hsF : s ∈ F <;> simp [h6, hsF, hk]

/-- The last period of the dephasing round has no noise. -/
theorem dephasingD_eq (φ : Slot L → ℝ) (J : Slot L → Slot L → ℝ) (F : Finset (Slot L)) :
    (dephasingRound φ J F).D = 1 := by
  have h0 : ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n],
      timeOrderedExp (fun _ => (0 : Matrix n n ℂ)) 1 = 1 := fun {n} _ _ _ => by
    have h := timeOrderedExp_diagonal (n := n) fun _ => 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, diagonal_zero] at h
    rw [h, diagonal_one]
  have hF : (fun t => hamiltonian slotData (periodPart L 6 (· ∈ F))
      (fun _ => (0 : Matrix Unit Unit ℂ)) (kickCoef φ) t) = fun _ => 0 := by
    funext t
    simp only [hamiltonian, kronecker_zero, zero_add]
    exact sum_eq_zero fun s hs => term_kickCoef_data φ (mem_filter.1 hs).2.1 t
  have hP : (fun t => pairHamiltonian (Toric.Edge L) (stepSet L 6)
      (fun _ => (0 : Matrix Unit Unit ℂ)) (fun _ _ _ => 0) t) = fun _ => 0 := by
    funext t
    simp [pairHamiltonian]
  change timeOrderedExp (fun t => hamiltonian slotData (periodPart L 6 (· ∈ F))
      (fun _ => (0 : Matrix Unit Unit ℂ)) (kickCoef φ) t) 1 *
    timeOrderedExp (fun t => pairHamiltonian (Toric.Edge L) (stepSet L 6)
      (fun _ => (0 : Matrix Unit Unit ℂ)) (fun _ _ _ => 0) t) 1 = 1
  rw [hF, hP, h0, Matrix.one_mul]

end LocalDecoder.Sweep.Circuit
