/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.FaultCriterion.Criterion

/-!
# Theorem 1 of arXiv:2611.24852: one code decides which faults are harmful

A circuit acts on qubits `β` prepared in `|0⟩`. Its operations are Clifford unitaries on any number
of qubits, measurements of Hermitian Pauli operators postselected on the value `+1`, and diagonal
one-qubit gates `diag (g j 0, g j 1)`, one for each label `j`. The `T` gate and its inverse are
special cases (`tEntries`). After the circuit an ideal decoder projects onto a stabilizer code `Q`.
Qubits that the paper removes are kept here, with their final values among the stabilizers of `Q`.

A fault configuration has at every operation an arbitrary Pauli error after it, on any number of
qubits, and a bit that says that the outcome is reported wrongly. There are no faults in or after
the decoder. Errors in the preparation are errors after an identity gate at the start.

## The proof

The paper injects the gates from resource states and uses the normal form of stabilizer states. Here
every gate is written as `∑ b, g j b |b⟩⟨b|` (`run_eq_sum`). The runs with projectors in place of
the gates form a map from the bits to the register, and `Tracks` follows this map.

## Main definitions

* `FaultCriterion.Op`, `FaultCriterion.run`: circuits and their runs with faults.
* `FaultCriterion.output`, `FaultCriterion.Harmless`: the decoded state, and harmless faults.
* `FaultCriterion.zFaults`: `Z` faults right after gates.

## Main statements

* `FaultCriterion.one_code_decides`: Theorem 1, for diagonal one-qubit gates.
* `FaultCriterion.one_code_decides_t`: the case of `T` gates and their inverses.

Gates that are not diagonal and diagonal gates on several qubits (Proposition 16 there) are not
treated, and neither are circuits with feedforward (Proposition 14 there). In the paper `E` is
unique up to the stabilizer of `C`; here only its existence is proved.
-/

open Matrix Pauli

namespace FaultCriterion

variable {β κ : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]

/-- The operations of a circuit on the qubits `β` with non-Clifford gates labelled by `κ`. -/
inductive Op (β κ : Type*) [Fintype β] [DecidableEq β] where
  /-- A Clifford unitary. -/
  | clifford (U : Clifford β)
  /-- A measurement of a Hermitian Pauli operator, postselected on the value `+1`. -/
  | measure (P : Pauli β) (hP : P.IsHermitian)
  /-- The diagonal gate with the label `j` on the qubit `q`. -/
  | gate (j : κ) (q : β)

/-- The label of a gate. -/
def Op.label : Op β κ → Option κ
  | .clifford _ => none
  | .measure _ _ => none
  | .gate j _ => some j

/-- The operator of an operation. The gate `j` is `diag (w j 0, w j 1)`. The bit `b` says whether
the outcome of a measurement is reported wrongly, so that the value `-1` is kept. -/
noncomputable def Op.toMatrix (w : κ → F2 → ℂ) (b : F2) :
    Op β κ → Matrix (β → F2) (β → F2) ℂ
  | .clifford U => ((U : Matrix.unitaryGroup (β → F2) ℂ) : Matrix (β → F2) (β → F2) ℂ)
  | .measure P _ => (2⁻¹ : ℂ) • (1 + F2.sign ℂ b • Pauli.toMatrix P)
  | .gate j q => Matrix.diagonal fun y => w j (y q)

/-- A fault at a location: a Pauli error on any qubits after the operation, and a wrong outcome,
which matters at measurements only. -/
abbrev Fault (β : Type*) := Symp β F2 × F2

/-- The state after a circuit with faults, not normalized. -/
noncomputable def run (w : κ → F2 → ℂ) :
    (cs : List (Op β κ)) → (Fin cs.length → Fault β) → ((β → F2) → ℂ) → (β → F2) → ℂ
  | [], _, ψ => ψ
  | c :: cs, F, ψ => run w cs (fun i => F i.succ) (W (F 0).1 *ᵥ (c.toMatrix w (F 0).2 *ᵥ ψ))

/-! ### The run is linear in every gate -/

/-- The labels of the gates of a circuit. -/
def labels (cs : List (Op β κ)) : List κ := cs.filterMap Op.label

omit [Fintype κ] [DecidableEq κ] in
theorem run_congr {w w' : κ → F2 → ℂ} : ∀ (cs : List (Op β κ)) (F : Fin cs.length → Fault β)
    (ψ : (β → F2) → ℂ), (∀ j ∈ labels cs, w j = w' j) → run w cs F ψ = run w' cs F ψ
  | [], _, _, _ => rfl
  | c :: cs, F, ψ, h => by
    have h1 : c.toMatrix w (F 0).2 = c.toMatrix w' (F 0).2 := by
      cases c with
      | clifford U => rfl
      | measure P hP => rfl
      | gate j q =>
        have : w j = w' j := h j (by simp [labels, Op.label])
        simp only [Op.toMatrix, this]
    rw [run, run, h1]
    exact run_congr cs _ _ fun j hj => h j (by
      cases c <;> simp_all [labels, Op.label])

omit [Fintype κ] [DecidableEq κ] in
theorem run_add_smul (w : κ → F2 → ℂ) : ∀ (cs : List (Op β κ)) (F : Fin cs.length → Fault β)
    (ψ φ : (β → F2) → ℂ) (c : ℂ), run w cs F (ψ + c • φ) = run w cs F ψ + c • run w cs F φ
  | [], _, _, _, _ => rfl
  | o :: cs, F, ψ, φ, c => by
    simp only [run]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      run_add_smul]

omit [Fintype κ] [DecidableEq κ] in
theorem run_zero (w : κ → F2 → ℂ) (cs : List (Op β κ)) (F : Fin cs.length → Fault β) :
    run w cs F 0 = 0 := by
  have h := run_add_smul w cs F 0 0 1
  rw [one_smul, one_smul, add_zero] at h
  exact left_eq_add.1 h

omit [Fintype κ] in
theorem run_update (w : κ → F2 → ℂ) (j : κ) (a b : F2 → ℂ) (c : ℂ) :
    ∀ (cs : List (Op β κ)) (F : Fin cs.length → Fault β) (ψ : (β → F2) → ℂ),
      (labels cs).Nodup → j ∈ labels cs →
      run (Function.update w j (a + c • b)) cs F ψ =
        run (Function.update w j a) cs F ψ + c • run (Function.update w j b) cs F ψ
  | [], _, _, _, hj => by simp [labels] at hj
  | o :: cs, F, ψ, hnd, hj => by
    by_cases ho : o.label = some j
    · -- the gate with the label `j`
      obtain ⟨q, rfl⟩ : ∃ q, o = .gate j q := by
        cases o with
        | clifford U => simp [Op.label] at ho
        | measure P hP => simp [Op.label] at ho
        | gate j' q => exact ⟨q, by simp only [Op.label, Option.some.injEq] at ho; rw [ho]⟩
      have hj' : j ∉ labels cs := by
        have : labels (Op.gate j q :: cs) = j :: labels cs := by simp [labels, Op.label]
        rw [this] at hnd
        exact (List.nodup_cons.1 hnd).1
      have hc : ∀ (x : F2 → ℂ) (φ : (β → F2) → ℂ), run (Function.update w j x) cs
          (fun i => F i.succ) φ = run w cs (fun i => F i.succ) φ := fun x φ =>
        run_congr cs _ _ fun i hi =>
          Function.update_of_ne (fun h => hj' (by rw [← h]; exact hi)) _ _
      simp only [run, hc]
      rw [← run_add_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 2
      ext y
      simp only [Op.toMatrix, Function.update_self, Matrix.mulVec_diagonal, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · have hj' : j ∈ labels cs := by
        cases o with
        | clifford U => simpa [labels, Op.label] using hj
        | measure P hP => simpa [labels, Op.label] using hj
        | gate j' q =>
          simp only [Op.label, Option.some.injEq] at ho
          have : j = j' ∨ j ∈ labels cs := by simpa [labels, Op.label] using hj
          exact this.resolve_left fun h => ho h.symm
      have hnd' : (labels cs).Nodup := by
        cases o with
        | clifford U => exact hnd
        | measure P hP => exact hnd
        | gate j' q => exact (List.nodup_cons.1 (show (j' :: labels cs).Nodup from hnd)).2
      have hc : ∀ x : F2 → ℂ, o.toMatrix (Function.update w j x) (F 0).2 =
          o.toMatrix w (F 0).2 := fun x => by
        cases o with
        | clifford U => rfl
        | measure P hP => rfl
        | gate j' q =>
          simp only [Op.label, Option.some.injEq] at ho
          simp only [Op.toMatrix, Function.update_of_ne ho]
      simp only [run, hc]
      exact run_update w j a b c cs _ _ hnd' hj'

/-- The projector onto the value `x j` in place of the gate `j`. -/
def pick (x : κ → F2) : κ → F2 → ℂ := fun j => Pi.single (x j) 1

/-- A run with gates is the sum over the bits `x` of the runs with projectors onto `x`, with the
entries of the gates as weights. This replaces the injection of the gates from resource states. -/
theorem run_eq_sum (g : κ → F2 → ℂ) (cs : List (Op β κ)) (F : Fin cs.length → Fault β)
    (ψ : (β → F2) → ℂ) (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) :
    run g cs F ψ = ∑ x : κ → F2, (∏ j, g j (x j)) • run (pick x) cs F ψ := by
  let f := (MultilinearMap.mk'
    (fun w => run w cs F ψ)
    (fun w j a b => by
      have := run_update w j a b 1 cs F ψ hnd (hall j)
      simpa only [one_smul] using this)
    (fun w j c b => by
      have h0 : run (Function.update w j 0) cs F ψ = 0 := by
        have := run_update w j 0 0 1 cs F ψ hnd (hall j)
        rw [one_smul, one_smul, add_zero] at this
        exact left_eq_add.1 this
      have := run_update w j 0 b c cs F ψ hnd (hall j)
      rwa [zero_add, h0, zero_add] at this) :
    MultilinearMap (RingHom.id ℂ) (fun _ : κ => F2 → ℂ) ((β → F2) → ℂ))
  have hg : g = fun j => ∑ b : F2, g j b • (Pi.single b 1 : F2 → ℂ) := by
    funext j b
    simp [Finset.sum_apply, Pi.single_apply]
  change f g = _
  conv_lhs => rw [hg]
  rw [f.map_sum]
  exact Finset.sum_congr rfl fun x _ => f.map_smul_univ _ _

/-! ### The runs keep the invariant -/

/-- The runs with projectors in place of the gates, as a map from the bits `x` to the register. -/
noncomputable def runMap (cs : List (Op β κ)) (F : Fin cs.length → Fault β)
    (M : Matrix (β → F2) (κ → F2) ℂ) : Matrix (β → F2) (κ → F2) ℂ :=
  Matrix.of fun y x => run (pick x) cs F (fun y' => M y' x) y

/-- One operation with its fault on a map from the bits to the register. -/
noncomputable def stepMap (o : Op β κ) (f : Fault β) (M : Matrix (β → F2) (κ → F2) ℂ) :
    Matrix (β → F2) (κ → F2) ℂ :=
  Matrix.of fun y x => (W f.1 *ᵥ (o.toMatrix (pick x) f.2 *ᵥ fun y' => M y' x)) y

omit [Fintype κ] [DecidableEq κ] in
theorem runMap_cons (o : Op β κ) (cs : List (Op β κ)) (F : Fin (o :: cs).length → Fault β)
    (M : Matrix (β → F2) (κ → F2) ℂ) :
    runMap (o :: cs) F M = runMap cs (fun i => F i.succ) (stepMap o (F 0) M) := rfl

omit [Fintype κ] [DecidableEq κ] in
theorem runMap_zero (cs : List (Op β κ)) (F : Fin cs.length → Fault β) :
    runMap cs F (0 : Matrix (β → F2) (κ → F2) ℂ) = 0 := by
  ext y x
  exact congrFun (run_zero (pick x) cs F) y

theorem stepMap_clifford (U : Clifford β) (f : Fault β) (M : Matrix (β → F2) (κ → F2) ℂ) :
    stepMap (.clifford U) f M = act (f.1, 0)
      (((U : Matrix.unitaryGroup (β → F2) ℂ) : Matrix (β → F2) (β → F2) ℂ) * M) := by
  rw [act]; simp only [W_zero, Matrix.mul_one]
  rfl

theorem W_single_Z (q : β) (y : β → F2) (φ : (β → F2) → ℂ) :
    (W (Z q : Pauli β).toSymp *ᵥ φ) y = F2.sign ℂ (y q) * φ y := by
  rw [W, herm_toSymp_Z]
  simp [Matrix.mulVec, dotProduct, toMatrix_Z_apply, F2.sign]

theorem stepMap_gate (j : κ) (q : β) (f : Fault β) (M : Matrix (β → F2) (κ → F2) ℂ) :
    stepMap (.gate j q) f M = act (f.1, 0)
      (proj (F2.sign ℂ (0 + 0)) ((Z q : Pauli β).toSymp, (Z j : Pauli κ).toSymp) M) := by
  have h : ∀ y x, proj (F2.sign ℂ (0 + 0)) ((Z q : Pauli β).toSymp, (Z j : Pauli κ).toSymp) M y x =
      pick x j (y q) * M y x := by
    intro y x
    have h1 : (W (Z q : Pauli β).toSymp * M * W (Z j : Pauli κ).toSymp) y x =
        F2.sign ℂ (y q) * F2.sign ℂ (x j) * M y x := by
      rw [W, W, herm_toSymp_Z, herm_toSymp_Z]
      simp [Matrix.mul_apply, toMatrix_Z_apply, F2.sign, mul_right_comm]
    rw [proj, act]
    simp only [Matrix.smul_apply, Matrix.add_apply, h1, add_zero, F2.sign_zero, one_smul,
      smul_eq_mul,
      pick]
    rcases F2.eq_zero_or_eq_one (y q) with hy | hy <;>
      rcases F2.eq_zero_or_eq_one (x j) with hx | hx <;> simp [hy, hx] <;> ring
  rw [act]; simp only [W_zero, Matrix.mul_one]
  ext y x
  refine congrFun (congrArg (W f.1 *ᵥ ·) (funext fun y' => ?_)) y
  rw [h]
  simp only [Op.toMatrix, Matrix.mulVec_diagonal]

/-- The bit of the sign of a Hermitian Pauli operator. -/
theorem exists_sgn {P : Pauli β} (hP : P.IsHermitian) :
    ∃ s : F2, Pauli.toMatrix P = F2.sign ℂ s • W P.toSymp := by
  rcases isHermitian_iff_eq_herm.1 hP with h | h
  · exact ⟨0, by rw [F2.sign_zero, one_smul]; exact congrArg _ h⟩
  · refine ⟨1, ?_⟩
    rw [F2.sign_one, neg_one_smul, ← toMatrix_neg]
    exact congrArg _ h

theorem stepMap_measure (P : Pauli β) (hP : P.IsHermitian) {s : F2}
    (hs : Pauli.toMatrix P = F2.sign ℂ s • W P.toSymp) (f : Fault β)
    (M : Matrix (β → F2) (κ → F2) ℂ) :
    stepMap (.measure P hP) f M = act (f.1, 0) (proj (F2.sign ℂ (s + f.2)) (P.toSymp, 0) M) := by
  rw [act, proj, act]; simp only [W_zero, Matrix.mul_one]
  have : (2⁻¹ : ℂ) • (M + F2.sign ℂ (s + f.2) • (W P.toSymp * M)) =
      ((2⁻¹ : ℂ) • (1 + F2.sign ℂ f.2 • Pauli.toMatrix P)) * M := by
    rw [hs, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, smul_smul, Matrix.smul_mul,
      F2.sign_add,
      mul_comm (F2.sign ℂ s)]
  rw [this]
  rfl

variable {V : Type*} [AddCommGroup V] [Module F2 V]

theorem act_ne_zero {g : PairSymp β κ} {M : Matrix (β → F2) (κ → F2) ℂ} (h : act g M ≠ 0) :
    M ≠ 0 := by
  rintro rfl
  exact h (by simp [act])

/-- The invariant is kept by a circuit. -/
theorem Tracks.runMap : ∀ (cs : List (Op β κ)) (Φ : V →ₗ[F2] (Fin cs.length → Fault β))
    {v : V → Matrix (β → F2) (κ → F2) ℂ} {L : Submodule F2 (PairSymp β κ)} {K : Submodule F2 V}
    {A : V →ₗ[F2] PairSymp β κ}, Tracks v L K A → runMap cs (Φ 0) (v 0) ≠ 0 →
    ∃ L' K' A', Tracks (fun F => runMap cs (Φ F) (v F)) L' K' A'
  | [], _, _, L, K, A, h, _ => ⟨L, K, A, h⟩
  | o :: cs, Φ, v, L, K, A, h, hne => by
    let Φ' : V →ₗ[F2] (Fin cs.length → Fault β) := LinearMap.funLeft F2 _ Fin.succ ∘ₗ Φ
    let p : V →ₗ[F2] PairSymp β κ :=
      (LinearMap.inl F2 _ _) ∘ₗ (LinearMap.fst F2 _ _) ∘ₗ (LinearMap.proj 0) ∘ₗ Φ
    let t : V →ₗ[F2] F2 := (LinearMap.snd F2 _ _) ∘ₗ (LinearMap.proj 0) ∘ₗ Φ
    have hne' : stepMap o (Φ 0 0) (v 0) ≠ 0 := by
      intro h0
      apply hne
      rw [runMap_cons, h0, runMap_zero]
    have step : ∃ L' K' A', Tracks (fun F => stepMap o (Φ F 0) (v F)) L' K' A' := by
      cases o with
      | clifford U =>
        obtain ⟨L', A', h'⟩ := h.clifford U
        exact ⟨L', K, p + A', by simp only [stepMap_clifford]; exact h'.fault p⟩
      | measure P hP =>
        obtain ⟨s, hs⟩ := exists_sgn hP
        have h0 : proj (F2.sign ℂ s) (P.toSymp, 0) (v 0) ≠ 0 := by
          rw [stepMap_measure P hP hs, map_zero] at hne'
          simpa using act_ne_zero hne'
        obtain ⟨L', K', A', h'⟩ := h.project (P.toSymp, 0) s t h0
        exact ⟨L', K', p + A', by
          simp only [stepMap_measure P hP hs]; exact h'.fault p⟩
      | gate j q =>
        have h0 : proj (F2.sign ℂ 0) ((Z q : Pauli β).toSymp, (Z j : Pauli κ).toSymp) (v 0) ≠ 0 :=
          by
          rw [stepMap_gate] at hne'
          simpa using act_ne_zero hne'
        obtain ⟨L', K', A', h'⟩ := h.project _ 0 0 h0
        exact ⟨L', K', p + A', by simp only [stepMap_gate]; exact h'.fault p⟩
    obtain ⟨L', K', A', h'⟩ := step
    exact Tracks.runMap cs Φ' h' hne

/-! ### The start and the end -/

/-- All qubits in `|0⟩`, for every value of the bits. -/
def initMap : Matrix (β → F2) (κ → F2) ℂ := Matrix.of fun y _ => if y = 0 then 1 else 0

/-- The symmetries of the initial map: `Z` operators on the register and `X` operators on the
inputs. -/
def initLagrangian : Submodule F2 (PairSymp β κ) :=
  (LinearMap.ker Symp.x).prod (LinearMap.ker Symp.z)

omit [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] in
theorem mem_initLagrangian {g : PairSymp β κ} :
    g ∈ initLagrangian ↔ Symp.x g.1 = 0 ∧ Symp.z g.2 = 0 := by
  simp [initLagrangian, Submodule.mem_prod]

omit [DecidableEq β] [DecidableEq κ] in
theorem isLagrangian_initLagrangian :
    IsLagrangian (initLagrangian : Submodule F2 (PairSymp β κ)) := by
  classical
  refine ⟨fun g hg h hh => ?_, fun x hx => ?_⟩
  · rw [mem_initLagrangian] at hg hh
    simp [pairForm, Symp.form_apply, hg.1, hg.2, hh.1, hh.2]
  · rw [mem_initLagrangian]
    constructor
    · funext j
      have := hx (Symp.mk 0 (Pi.single j 1), 0) (mem_initLagrangian.2 (by simp))
      simpa [pairForm, Symp.form_apply] using this
    · funext j
      have := hx (0, Symp.mk (Pi.single j 1) 0) (mem_initLagrangian.2 (by simp))
      simpa [pairForm, Symp.form_apply] using this

theorem tracks_initMap :
    Tracks (fun _ : V => (initMap : Matrix (β → F2) (κ → F2) ℂ)) initLagrangian ⊤ 0 := by
  refine ⟨isLagrangian_initLagrangian, fun g hg => ?_, fun F _ => ⟨1, one_ne_zero, ?_⟩,
    fun F hF => absurd Submodule.mem_top hF⟩
  · obtain ⟨h1, h2⟩ := mem_initLagrangian.1 hg
    have e1 : ∃ c : ℂ, W g.1 * (initMap : Matrix (β → F2) (κ → F2) ℂ) = c • initMap := by
      refine ⟨Complex.I ^ (herm g.1).phase.val, ?_⟩
      ext y x
      by_cases hy : y = 0 <;> simp [Matrix.mul_apply, initMap, Pauli.toMatrix_apply, h1, hy]
    have e2 : ∃ c : ℂ, (initMap : Matrix (β → F2) (κ → F2) ℂ) * W g.2 = c • initMap := by
      refine ⟨Complex.I ^ (herm g.2).phase.val, ?_⟩
      ext y x
      simp [Matrix.mul_apply, initMap, Pauli.toMatrix_apply, h2, mul_comm]
    obtain ⟨c, hc⟩ := e1
    obtain ⟨d, hd⟩ := e2
    exact ⟨c * d, by rw [act, hc, Matrix.smul_mul, hd, smul_smul]⟩
  · rw [LinearMap.zero_apply, act_zero, one_smul]

/-- The invariant is kept by a list of projections without faults. -/
theorem Tracks.mul_prod {v : V → Matrix (β → F2) (κ → F2) ℂ} {L : Submodule F2 (PairSymp β κ)}
    {K : Submodule F2 V} {A : V →ₗ[F2] PairSymp β κ} (h : Tracks v L K A) :
    ∀ Ps : List (Pauli β), (∀ P ∈ Ps, P.IsHermitian) →
      (Ps.map fun P => (2 : ℂ)⁻¹ • (1 + Pauli.toMatrix P)).prod * v 0 ≠ 0 →
      ∃ L' K' A',
        Tracks (fun F => (Ps.map fun P => (2 : ℂ)⁻¹ • (1 + Pauli.toMatrix P)).prod * v F) L' K' A'
  | [], _, _ => ⟨L, K, A, by simpa using h⟩
  | P :: Ps, hP, hne => by
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc] at hne ⊢
    obtain ⟨L', K', A', h'⟩ := h.mul_prod Ps (fun P' h1 => hP P' (List.mem_cons_of_mem _ h1))
      fun h0 => hne (by rw [h0, Matrix.mul_zero])
    obtain ⟨s, hs⟩ := exists_sgn (hP P List.mem_cons_self)
    have e : ∀ M : Matrix (β → F2) (κ → F2) ℂ,
        ((2 : ℂ)⁻¹ • (1 + Pauli.toMatrix P)) * M = proj (F2.sign ℂ s) (P.toSymp, 0) M := fun M => by
      rw [proj, act]; simp only [W_zero, Matrix.mul_one]
      rw [hs, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    simp only [e] at hne ⊢
    obtain ⟨L'', K'', A'', h''⟩ := h'.project (P.toSymp, 0) s 0 hne
    exact ⟨L'', K'', A'', by simpa only [LinearMap.zero_apply, add_zero] using h''⟩

/-- The invariant is kept by the projection onto a stabilizer code. -/
theorem Tracks.mul_projector {v : V → Matrix (β → F2) (κ → F2) ℂ}
    {L : Submodule F2 (PairSymp β κ)} {K : Submodule F2 V} {A : V →ₗ[F2] PairSymp β κ}
    (h : Tracks v L K A) (Q : StabCode β) (hne : Q.projector * v 0 ≠ 0) :
    ∃ L' K' A', Tracks (fun F => Q.projector * v F) L' K' A' := by
  classical
  let e := Fintype.equivFin Q
  have hgen : Q.IsGeneratedBy fun i => ((e.symm i : Q) : Pauli β) := by
    change Subgroup.closure (Set.range fun i => ((e.symm i : Q) : Pauli β)) = Q.toSubgroup
    have : (Set.range fun i => ((e.symm i : Q) : Pauli β)) = (Q.toSubgroup : Set (Pauli β)) := by
      ext P
      constructor
      · rintro ⟨i, rfl⟩
        exact (e.symm i).property
      · intro hP
        exact ⟨e ⟨P, hP⟩, by simp⟩
    rw [this, Subgroup.closure_eq]
  have hprod := hgen.projector_eq_prod
  rw [show (List.ofFn fun i => (2 : ℂ)⁻¹ • (1 + Pauli.toMatrix ((e.symm i : Q) : Pauli β))) =
    (List.ofFn fun i => ((e.symm i : Q) : Pauli β)).map
      fun P => (2 : ℂ)⁻¹ • (1 + Pauli.toMatrix P) from by rw [List.map_ofFn]; rfl] at hprod
  rw [hprod] at hne ⊢
  refine h.mul_prod _ (fun P hP => ?_) hne
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
  exact Q.isHermitian (e.symm i).property

/-! ### The theorem -/

/-- The state after a circuit on qubits prepared in `|0⟩` and an ideal decoder, which projects onto
the code of `Q`. The state is not normalized; it is zero if the run is discarded with certainty. -/
noncomputable def output (g : κ → F2 → ℂ) (cs : List (Op β κ)) (Q : StabCode β)
    (F : Fin cs.length → Fault β) : (β → F2) → ℂ :=
  Q.projector *ᵥ run g cs F (Pi.single 0 1)

/-- A configuration is harmless if the state is discarded or is the target. -/
def Harmless (g : κ → F2 → ℂ) (cs : List (Op β κ)) (Q : StabCode β) (τ : (β → F2) → ℂ)
    (F : Fin cs.length → Fault β) : Prop := ∃ c : ℂ, output g cs Q F = c • τ

/-- The resource state of the gates, one qubit for each gate, not normalized: `⊗_j G_j |+⟩`. -/
def resource (g : κ → F2 → ℂ) : (κ → F2) → ℂ := fun x => ∏ j, g j (x j)

theorem output_eq (g : κ → F2 → ℂ) (cs : List (Op β κ)) (Q : StabCode β)
    (F : Fin cs.length → Fault β) (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) :
    output g cs Q F = (Q.projector * runMap cs F initMap) *ᵥ resource g := by
  rw [output, ← Matrix.mulVec_mulVec, run_eq_sum g cs F _ hnd hall]
  congr 1
  have h0 : (Pi.single 0 1 : (β → F2) → ℂ) = fun y => if y = 0 then 1 else 0 :=
    funext fun y => Pi.single_apply 0 1 y
  rw [h0]
  ext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, runMap,
    Matrix.of_apply, resource, initMap, mul_comm]

/-- The configuration with a fault `Z` right after each gate `j` with `a j = 1`. -/
def zFaults (cs : List (Op β κ)) (a : κ → F2) : Fin cs.length → Fault β := fun i =>
  match cs.get i with
  | .clifford _ => 0
  | .measure _ _ => 0
  | .gate j q => (a j • (Z q : Pauli β).toSymp, 0)

omit [Fintype κ] [DecidableEq κ] in
theorem run_zFaults (x a : κ → F2) : ∀ (cs : List (Op β κ)) (ψ : (β → F2) → ℂ),
    run (pick x) cs (zFaults cs a) ψ =
      F2.sign ℂ ((labels cs).map fun j => a j * x j).sum • run (pick x) cs 0 ψ
  | [], ψ => by simp [run, labels]
  | o :: cs, ψ => by
    have hlin : ∀ (s : ℂ) (φ : (β → F2) → ℂ),
        run (pick x) cs 0 (s • φ) = s • run (pick x) cs 0 φ := fun s φ => by
      have := run_add_smul (pick x) cs 0 0 φ s
      rwa [zero_add, run_zero, zero_add] at this
    have h1 : run (pick x) (o :: cs) (zFaults (o :: cs) a) ψ = run (pick x) cs (zFaults cs a)
        (W (zFaults (o :: cs) a 0).1 *ᵥ (o.toMatrix (pick x) (zFaults (o :: cs) a 0).2 *ᵥ ψ)) := rfl
    have h2 : run (pick x) (o :: cs) 0 ψ =
        run (pick x) cs 0 (W (0 : Symp β F2) *ᵥ (o.toMatrix (pick x) 0 *ᵥ ψ)) := rfl
    rw [h1, h2, run_zFaults x a cs]
    cases o with
    | clifford U => rfl
    | measure P hP => rfl
    | gate j q =>
      have h3 : W (a j • (Z q : Pauli β).toSymp) *ᵥ ((Op.gate j q).toMatrix (pick x) 0 *ᵥ ψ) =
          F2.sign ℂ (a j * x j) • ((Op.gate j q).toMatrix (pick x) 0 *ᵥ ψ) := by
        rcases F2.eq_zero_or_eq_one (a j) with h | h
        · rw [h, zero_smul, W_zero, Matrix.one_mulVec, zero_mul, F2.sign_zero, one_smul]
        · rw [h, one_smul, one_mul]
          ext y
          rw [W_single_Z]
          simp only [Op.toMatrix, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, pick]
          by_cases hy : y q = x j
          · rw [hy]
          · rw [Pi.single_eq_of_ne hy]; ring
      have h4 : (labels (Op.gate j q :: cs)) = j :: labels cs := by simp [labels, Op.label]
      rw [h4, List.map_cons, List.sum_cons, F2.sign_add, W_zero, Matrix.one_mulVec, mul_comm,
        mul_smul,
        ← hlin (F2.sign ℂ (a j * x j))]
      exact congrArg _ (congrArg _ h3)

/-- A `Z` fault right after a gate is a `Z` error on its resource state. -/
theorem runMap_zFaults (cs : List (Op β κ)) (hnd : (labels cs).Nodup)
    (hall : ∀ j, j ∈ labels cs) (a : κ → F2) (M : Matrix (β → F2) (κ → F2) ℂ) :
    runMap cs (zFaults cs a) M = runMap cs 0 M * W (Symp.mk 0 a) := by
  ext y x
  have h1 : ((labels cs).map fun j => a j * x j).sum = a ⬝ᵥ x := by
    rw [← List.sum_toFinset _ hnd, dotProduct]
    exact Finset.sum_congr (Finset.eq_univ_iff_forall.2 fun j => List.mem_toFinset.2 (hall j))
      fun _ _ => rfl
  have h2 : (runMap cs 0 M * W (Symp.mk 0 a)) y x = F2.sign ℂ (a ⬝ᵥ x) * runMap cs 0 M y x := by
    have h3 : numY (Symp.mk 0 a : Symp κ F2) = 0 := by simp [numY]
    simp [Matrix.mul_apply, Pauli.toMatrix_apply, F2.sign, mul_comm, h3]
  rw [h2]
  simp only [runMap, Matrix.of_apply]
  rw [run_zFaults, h1]
  rfl

/-- **Theorem 1 of arXiv:2611.24852.** Consider a circuit of Clifford gates, postselected Pauli
measurements and diagonal one-qubit gates such as `T`, that prepares a target `τ` of the code of `Q`
when no fault occurs and ends with the ideal decoder of `Q`. Suppose that every Pauli operator that
fixes `τ` is a stabilizer in `Q`. Then there are a stabilizer code `C` with one qubit for each gate
and linear maps `D` and `E` such that a configuration `F` of Pauli faults and wrong outcomes is
harmless if and only if `D F ≠ 0` or `Π_C E(F) |χ⟩ ∈ ℂ Π_C |χ⟩`, where `|χ⟩` is the resource state
of the gates.

If `D F ≠ 0`, the run is discarded with certainty. A `Z` fault right after a gate has `D = 0`, and
`E` maps it to `Z` on the qubit of this gate, up to the stabilizer of `C`. The code `C` encodes as
many qubits as `Q`, and no logical operator of `C` fixes the projected resource state. -/
theorem one_code_decides (g : κ → F2 → ℂ) (cs : List (Op β κ)) (hnd : (labels cs).Nodup)
    (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (τ : (β → F2) → ℂ)
    (hgood : Harmless g cs Q τ 0) (hkept : output g cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) :
    ∃ (C : StabCode κ) (m : ℕ) (D : (Fin cs.length → Fault β) →ₗ[F2] (Fin m → F2))
      (E : (Fin cs.length → Fault β) →ₗ[F2] Symp κ F2),
      C.projector *ᵥ resource g ≠ 0 ∧ (∀ F, D F ≠ 0 → output g cs Q F = 0) ∧
      (∀ a, D (zFaults cs a) = 0 ∧ E (zFaults cs a) + Symp.mk 0 a ∈ C.hat) ∧
      C.numLogical = Q.numLogical ∧
      (∀ q ∈ Symp.dual C.hat, (∃ c : ℂ, C.projector *ᵥ (Pauli.toMatrix (herm q) *ᵥ resource g) =
        c • (C.projector *ᵥ resource g)) → q ∈ C.hat) ∧
      ∀ F, Harmless g cs Q τ F ↔ D F ≠ 0 ∨
        ∃ c : ℂ, C.projector *ᵥ (Pauli.toMatrix (herm (E F)) *ᵥ resource g) =
          c • (C.projector *ᵥ resource g) := by
  obtain ⟨a, ha⟩ := hgood
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hkept (by rw [ha, zero_smul])
  have hM : Q.projector * runMap cs 0 (initMap : Matrix (β → F2) (κ → F2) ℂ) ≠ 0 := by
    intro h0
    exact hkept (by rw [output_eq g cs Q 0 hnd hall, h0, Matrix.zero_mulVec])
  obtain ⟨L, K, A, h⟩ := Tracks.runMap cs LinearMap.id
    (tracks_initMap (V := Fin cs.length → Fault β) (β := β) (κ := κ))
    fun h0 => hM (by rw [show runMap cs 0 initMap = 0 from h0, Matrix.mul_zero])
  obtain ⟨L', K', A', h'⟩ := h.mul_projector Q hM
  have hout := fun F => output_eq g cs Q F hnd hall
  obtain ⟨C, m, D, E, h1, h2, h4, h5, h6, h3⟩ := h'.criterion Q
    (fun F P hP => by rw [← Matrix.mul_assoc, toMatrix_mul_projector Q hP]) (resource g)
    (by rw [LinearMap.id_apply, ← hout]; exact hkept)
    (fun P hP => by
      rw [LinearMap.id_apply, ← hout, ha, Matrix.mulVec_smul] at hP
      exact hτ P (smul_right_injective _ ha0 hP))
  refine ⟨C, m, D, E, h1, fun F hF => by rw [hout]; exact h2 F hF,
    fun a => h4 _ _ ?_, h5, h6, fun F => ?_⟩
  · change Q.projector * runMap cs (zFaults cs a) initMap = Q.projector * runMap cs 0 initMap * _
    rw [runMap_zFaults cs hnd hall, Matrix.mul_assoc]
  rw [← h3 F]
  simp only [LinearMap.id_apply, ← hout, Harmless, ha, smul_smul]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c * a⁻¹, by rw [hc, mul_assoc, inv_mul_cancel₀ ha0, mul_one]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c * a, hc⟩

/-- The entries of `T` or, where `r j` holds, of its inverse. -/
noncomputable def tEntries (r : κ → Bool) (j : κ) (b : F2) : ℂ :=
  if b = 0 then 1 else Complex.exp ((if r j then -1 else 1) * (Real.pi / 4) * Complex.I)

/-- Theorem 1 of arXiv:2611.24852 for circuits with `T` gates and their inverses. -/
theorem one_code_decides_t (r : κ → Bool) (cs : List (Op β κ)) (hnd : (labels cs).Nodup)
    (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (τ : (β → F2) → ℂ)
    (hgood : Harmless (tEntries r) cs Q τ 0) (hkept : output (tEntries r) cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) :
    ∃ (C : StabCode κ) (m : ℕ) (D : (Fin cs.length → Fault β) →ₗ[F2] (Fin m → F2))
      (E : (Fin cs.length → Fault β) →ₗ[F2] Symp κ F2),
      C.projector *ᵥ resource (tEntries r) ≠ 0 ∧
      (∀ F, D F ≠ 0 → output (tEntries r) cs Q F = 0) ∧
      (∀ a, D (zFaults cs a) = 0 ∧ E (zFaults cs a) + Symp.mk 0 a ∈ C.hat) ∧
      C.numLogical = Q.numLogical ∧
      (∀ q ∈ Symp.dual C.hat, (∃ c : ℂ,
        C.projector *ᵥ (Pauli.toMatrix (herm q) *ᵥ resource (tEntries r)) =
          c • (C.projector *ᵥ resource (tEntries r))) → q ∈ C.hat) ∧
      ∀ F, Harmless (tEntries r) cs Q τ F ↔ D F ≠ 0 ∨
        ∃ c : ℂ, C.projector *ᵥ (Pauli.toMatrix (herm (E F)) *ᵥ resource (tEntries r)) =
          c • (C.projector *ᵥ resource (tEntries r)) :=
  one_code_decides (tEntries r) cs hnd hall Q τ hgood hkept hτ

end FaultCriterion
