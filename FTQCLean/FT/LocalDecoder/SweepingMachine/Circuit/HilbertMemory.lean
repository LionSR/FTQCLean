/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.Duality
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorOverlap
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.CircuitHilbert

/-!
# A translation-invariant memory for the physical syndrome extraction of the toric code

The circuit is the one of `Codes/Quantum/Toric/Circuit/Extraction.lean`: in every round the ancillas
are prepared, four layers of CNOT gates act, and the ancillas are measured. `memoryOperator hs rs`
is the operator on the Hilbert space of the data qubits for the history `hs` of faults and the
measured records `rs`: the product of the Kraus operators of all rounds with a Pauli operator after
every faulty location, wrong readouts, and a perfect syndrome measurement at the end.

* `evolved_dual`, `records_dual`: the `X` errors and the plaquettes of a history are the `Z` errors
  and the stars of the dual history.
* `correction`: the Pauli correction that two copies of a machine compute from the records alone.
* `Restores`: for every encoded state and all records, the branch operator followed by the
  correction gives the state back, up to a phase, or zero if the records do not occur.
* `restores_of_not_fails`: if the frame circuit of `CircuitFrame.lean` fails neither for a history
  nor for its dual, the memory restores all encoded states.
* `restores_superposition`: the same for superpositions of Pauli errors at the faulty locations.
* `physical_invariant_memory`: for every `L ≥ 5000` there is one `InvariantMachine` with at most
  `2 (log₂ L)²` bits for every site, such that for every number `T` of rounds and all local
  stochastic noise of rate `exp(-A)`, `A ≥ 828`, on the locations of the physical circuit, two
  copies of the machine restore all encoded states, except with probability at most
  `2 (T+1) L² exp(-A L^(1/7) / 63)`.

## Limits

The noise is given by a probability distribution of the set of faulty locations; at these locations
the Pauli errors and wrong readouts are arbitrary. A general noise channel is not treated. The
encoded state is prepared without errors. The last syndrome measurement is perfect, and its outcome
is repeated for the machines during the last `ℓ + 1` rounds. The processors of the decoder have no
faults, and the corrections are applied without faults at the end. The rate `exp(-828)` is only a
proof that there is a threshold.
-/

open Finset Peeling UnionFind Matrix

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Wire Slot install records evolved memoryOperator)
open Toric.Extraction.CircuitDual (physical)

variable {L T : ℕ}

/-! ### The dual history -/

/-- The history as seen by the `X` errors: every fault is replaced by its dual. -/
def dualHist (hs : List (List (Toric.Extraction.Fault L))) :
    List (List (Toric.Extraction.Fault L)) := hs.map (List.map (physical L).fault)

/-- The dual location. -/
def dualSlot (s : Slot L) : Slot L :=
  match s with
  | .prep w => .prep ((physical L).wire w)
  | .cnot d a => .cnot d ((physical L).anc a)
  | .read a => .read ((physical L).anc a)
  | .readIdle e => .readIdle ((physical L).edge e)
  | .finalIdle e => .finalIdle ((physical L).edge e)

theorem dualSlot_injective : Function.Injective (dualSlot (L := L)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [dualSlot]

theorem slot_dual (f : Toric.Extraction.Fault L) :
    ((physical L).fault f).slot = dualSlot f.slot := by cases f <;> rfl

theorem output_install_dual (fs : List (Toric.Extraction.Fault L)) (e : Toric.Edge L) :
    (install (fs.map (physical L).fault)).output.z ((physical L).edge e) =
      (install fs).output.x e := by
  have h1 := congrFun (Toric.Extraction.install_output .z (fs.map (physical L).fault))
    ((physical L).edge e)
  have h2 := congrFun (Toric.Extraction.install_output .x fs) e
  refine h1.trans (Eq.trans ?_ h2.symm)
  clear h1 h2
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    congr 1
    exact Toric.Extraction.CircuitDual.output_dual f e

theorem flip_install_dual (hL : 2 ≤ L) (fs : List (Toric.Extraction.Fault L)) (p : Toric.Site L) :
    (install (fs.map (physical L).fault)).flip (.inl p) = (install fs).flip (.inr p) := by
  rw [Toric.Extraction.install_flip, Toric.Extraction.install_flip]
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    congr 1
    have h := Toric.Extraction.CircuitDual.column_dual hL 0 0 f p
    simpa [Toric.Extraction.detectorColumn] using h

theorem evolved_dual (hs : List (List (Toric.Extraction.Fault L))) :
    ∀ (P P' : Pauli (Toric.Edge L)), (∀ e, P'.z ((physical L).edge e) = P.x e) →
      ∀ e, (evolved (dualHist hs) P').z ((physical L).edge e) = (evolved hs P).x e := by
  induction hs with
  | nil => exact fun P P' h => h
  | cons fs hs ih =>
    intro P P' h
    refine ih ((install fs).output * P) _ fun e => ?_
    exact congrArg₂ (· + ·) (output_install_dual fs e) (h e)

/-- **The plaquettes of a history read what the stars of the dual history read.** -/
theorem records_dual (hL : 2 ≤ L) (hs : List (List (Toric.Extraction.Fault L))) (t : ℕ)
    (ht : t ≤ hs.length) (p : Toric.Site L) :
    (records hL (dualHist hs) 1).getD t 0 (.inl p) = (records hL hs 1).getD t 0 (.inr p) := by
  have hlen : (dualHist hs).length = hs.length := List.length_map _
  rw [records_getD hL _ 1 t (hlen ▸ ht), records_getD hL _ 1 t ht, hlen, Pi.add_apply,
    Pi.add_apply, Toric.syndrome_checks, Toric.syndrome_checks]
  have h1 : (dualHist hs).take t = dualHist (hs.take t) := List.map_take.symm
  congr 1
  · rw [h1]
    exact congrFun (Toric.Extraction.CircuitDual.boundary_dual _ _
      (evolved_dual (hs.take t) 1 1 fun _ => rfl)) p
  · by_cases h : t < hs.length
    · rw [ite_eq_left h, ite_eq_left h]
      have h2 : (dualHist hs).getD t [] = (hs.getD t []).map (physical L).fault := by
        simp [dualHist, List.getD, h]
      rw [ins, ins, h2]
      exact flip_install_dual hL _ p
    · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem At.dual {Φ : Finset (Fin T × Slot L)} [DecidableEq (Fin T × Slot L)]
    {hs : List (List (Toric.Extraction.Fault L))}
    (h : At Φ hs) : At (Φ.image (Prod.map id dualSlot)) (dualHist hs) where
  length_eq := (List.length_map _).trans h.length_eq
  mem s f hf := by
    have hs' : (s : ℕ) < hs.length := h.length_eq ▸ s.isLt
    have h2 : (dualHist hs).getD s [] = (hs.getD s []).map (physical L).fault := by
      simp [dualHist, List.getD, hs']
    rw [h2] at hf
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
    exact mem_image.2 ⟨_, h.mem s f' hf', by rw [slot_dual]; rfl⟩

/-! ### The correction and the residual error -/

variable [NeZero L]

/-- The outcomes of the stars in the record `rs`. After the last round of the record its last entry,
the perfect syndrome, is repeated. -/
def starOutcomes (T : ℕ) (rs : List (Anc L → F2)) (t : ℕ) (x : Site 2 L) : F2 :=
  rs.getD (min t T) 0 (.inl (starAt x))

/-- The outcomes of the plaquettes in the record `rs`. -/
def faceOutcomes (T : ℕ) (rs : List (Anc L → F2)) (t : ℕ) (x : Site 2 L) : F2 :=
  rs.getD (min t T) 0 (.inr (starAt x))

/-- The sum of all corrections of a machine with the outcomes `m`, until `ℓ` rounds after the
round `T`. -/
def corrections {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) (m : ℕ → Site 2 L → F2)
    (q : Qubit L) : F2 :=
  ∑ t ∈ range (T + 1 + ℓ), M.out (M.run m (t + 1) q.1) q.2

/-- **The correction from a record**: a copy of the machine that sees the stars gives its `Z` part,
and a copy that sees the plaquettes gives its `X` part. -/
def correction {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) (rs : List (Anc L → F2)) :
    Pauli (Toric.Edge L) where
  x e := corrections M ℓ T (faceOutcomes T rs) (edgeAt.symm ((physical L).edge e))
  z e := corrections M ℓ T (starOutcomes T rs) (edgeAt.symm e)
  phase := 0

theorem starOutcomes_records (hL : 2 ≤ L) {hs : List (List (Toric.Extraction.Fault L))}
    (hT : hs.length = T) :
    starOutcomes T (records hL hs 1) = circuitOutcome (errorsOf hs) T := by
  subst hT
  funext t x
  unfold starOutcomes
  rw [record_eq_outcome hL hs _ (min_le_right _ _)]
  unfold circuitOutcome
  by_cases h : t < hs.length
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.1 h), ite_eq_right h, ite_eq_right (lt_irrefl _)]

theorem faceOutcomes_records (hL : 2 ≤ L) {hs : List (List (Toric.Extraction.Fault L))}
    (hT : hs.length = T) :
    faceOutcomes T (records hL hs 1) = starOutcomes T (records hL (dualHist hs) 1) := by
  funext t x
  exact (records_dual hL hs _ (hT ▸ min_le_right _ _) _).symm

/-- The two cuts of the physical torus where the winding is counted. -/
def cutAt (L : ℕ) [NeZero L] : Toric.Site L := (cyc L (0 + 1), cyc L (-0 - 1))

theorem winding_edgeAt {u : Toric.Edge L → F2} (h : (fun q => u (edgeAt q)) ∈ noWinding 2 L) :
    Toric.winding (cutAt L) u = 0 := by
  have h1 : (∑ x : Site 2 L with x 1 = 0, u (edgeAt (x, 1))) = 0 := h 1
  have h0 : (∑ x : Site 2 L with x 0 = 0, u (edgeAt (x, 0))) = 0 := h 0
  refine Prod.ext ?_ ?_
  · change ∑ j, u (.inl ((cutAt L).1, j)) = 0
    refine (sum_bij' (fun j _ => ![-(cyc L).symm j, 0]) (fun x _ => cyc L (-x 0))
      ?_ ?_ ?_ ?_ ?_).trans h1
    · intro j _; simp
    · intro x _; exact mem_univ _
    · intro j _; simp
    · intro x hx
      have := (mem_filter.1 hx).2
      funext i; fin_cases i <;> simp [this]
    · intro j _
      simp [edgeAt, cutAt]
  · change ∑ i, u (.inr (i, (cutAt L).2)) = 0
    refine (sum_bij' (fun i _ => ![0, (cyc L).symm i]) (fun x _ => cyc L (x 1))
      ?_ ?_ ?_ ?_ ?_).trans h0
    · intro j _; simp
    · intro x _; exact mem_univ _
    · intro j _; simp
    · intro x hx
      have := (mem_filter.1 hx).2
      funext i; fin_cases i <;> simp [this]
    · intro j _
      simp [edgeAt, cutAt]

/-- **If the frame circuit does not fail, the correction of the `Z` errors is right.** -/
theorem residual_of_not_fails (hL : 2 ≤ L) {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ}
    {hs : List (List (Toric.Extraction.Fault L))} (hT : hs.length = T)
    (h : ¬ CircuitFails M ℓ T (errorsOf hs)) :
    let u : Toric.Edge L → F2 := fun e => (evolved hs 1).z e +
      corrections M ℓ T (starOutcomes T (records hL hs 1)) (edgeAt.symm e)
    Toric.boundary u = 0 ∧ Toric.winding (cutAt L) u = 0 := by
  intro u
  have h1 := not_not.1 h
  have h2 : (fun q => u (edgeAt q)) = fun e => start (errorsOf hs) T e +
      ∑ t ∈ range (T + 1 + ℓ), M.out (M.run (circuitOutcome (errorsOf hs) T) (t + 1) e.1) e.2 := by
    funext q
    have h3 := congrFun (start_eq_evolved hs T hT.ge) q
    rw [List.take_of_length_le hT.le] at h3
    rw [h3]
    simp only [u, corrections, starOutcomes_records hL hT, Equiv.symm_apply_apply]
  rw [← h2] at h1
  refine ⟨funext fun v => ?_, winding_edgeAt h1.2⟩
  obtain ⟨x, rfl⟩ := starAt.surjective v
  rw [← relBd_edgeAt]
  exact congrFun h1.1 x

omit [NeZero L] in
/-- A chain of `X` errors is closed and does not wind if its dual chain of `Z` errors does not. -/
theorem closed_of_dual {u v : Toric.Edge L → F2} (h : ∀ e, u ((physical L).edge e) = v e)
    {c : Toric.Site L} (hb : Toric.boundary u = 0) (hw : Toric.winding c u = 0) :
    Toric.plaquetteBoundary v = 0 ∧
      Toric.dualWinding ((finRotate L).symm c.1, finRotate L c.2) v = 0 := by
  refine ⟨(Toric.Extraction.CircuitDual.boundary_dual u v h).symm.trans hb, ?_⟩
  have h1 : ∑ j, u (.inl (c.1, j)) = 0 := congrArg Prod.fst hw
  have h2 : ∑ i, u (.inr (i, c.2)) = 0 := congrArg Prod.snd hw
  have g1 : ∀ i, v (.inl (i, finRotate L c.2)) = u (.inr (i, c.2)) := by
    intro i
    rw [← h]
    change u (.inr (i, (finRotate L).symm (finRotate L c.2))) = _
    rw [Equiv.symm_apply_apply]
  have g2 : ∀ j, v (.inr ((finRotate L).symm c.1, j)) = u (.inl (c.1, j)) := by
    intro j
    rw [← h]
    change u (.inl (finRotate L ((finRotate L).symm c.1), j)) = _
    rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · change ∑ i, v (.inl (i, finRotate L c.2)) = 0
    simp only [g1, h2]
  · change ∑ j, v (.inr ((finRotate L).symm c.1, j)) = 0
    simp only [g2, h1]

/-- **If the frame circuit fails neither for the history nor for its dual, the correction times the
error is a stabilizer**, up to a phase. -/
theorem correction_mul_mem (hL : 2 ≤ L) {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ}
    {hs : List (List (Toric.Extraction.Fault L))} (hT : hs.length = T)
    (hz : ¬ CircuitFails M ℓ T (errorsOf hs))
    (hx : ¬ CircuitFails M ℓ T (errorsOf (dualHist hs))) :
    ∃ a : ZMod 4, GenPauli.scalar a * (correction M ℓ T (records hL hs 1) * evolved hs 1) ∈
      (toricCode L hL).toStabCode := by
  have hcancel : ∀ {A : Type} (f : (Toric.Edge L → F2) → A) [AddCommGroup A]
      (_ : ∀ a : A, a + a = 0) (_ : ∀ a b, f (a + b) = f a + f b) (a b : Toric.Edge L → F2),
      f (a + b) = 0 → f b = f a := by
    intro A f _ hA hf a b h
    rw [hf] at h
    exact (eq_neg_of_add_eq_zero_right h).trans (neg_eq_of_add_eq_zero_left (hA _))
  have hF : ∀ a : F2 × F2, a + a = 0 := by decide
  obtain ⟨z1, z2⟩ := residual_of_not_fails hL hT hz
  obtain ⟨x1, x2⟩ := residual_of_not_fails hL (hs := dualHist hs)
    ((List.length_map _).trans hT) hx
  obtain ⟨x3, x4⟩ := closed_of_dual (v := (evolved hs 1).x +
    (correction M ℓ T (records hL hs 1)).x) (fun e => by
      have h1 := evolved_dual hs 1 1 (fun _ => rfl) e
      rw [h1, ← faceOutcomes_records hL hT]
      rfl) x1 x2
  refine (Toric.pauliCorrection_iff hL (cutAt L)
    ((finRotate L).symm (cutAt L).1, finRotate L (cutAt L).2) _ _).2 ⟨?_, ?_, ?_⟩
  · rw [Toric.syndrome_checks, Toric.syndrome_checks]
    congr 1
    · exact hcancel (Toric.boundary (L := L)) F2.vec_add_self (map_add _) _ _ z1
    · exact hcancel (Toric.plaquetteBoundary (L := L)) F2.vec_add_self
        (fun a b => funext fun p => congrFun (map_add Toric.boundary (Toric.dualChain a)
          (Toric.dualChain b)) p.swap) _ _ x3
  · exact hcancel (Toric.winding (cutAt L)) hF (map_add _) _ _ z2
  · exact hcancel (Toric.dualWinding _) hF
      (fun a b => map_add (Toric.winding _) (Toric.dualChain a) (Toric.dualChain b)) _ _ x4

/-! ### The memory on Hilbert space -/

/-- **The memory restores the state**: for every encoded state `ψ` and every sequence `rs` of
measured records, the physical branch operator of the history `hs` followed by the correction that
the machines compute from `rs` gives `ψ` up to a phase if `rs` is the record of the history, and
zero otherwise. -/
def Restores (hL : 2 ≤ L) {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ)
    (hs : List (List (Toric.Extraction.Fault L))) : Prop :=
  ∀ ψ ∈ (toricCode L hL).toStabCode.codeSpace, ∀ rs : List (Anc L → F2),
    ∃ c : ℂ, Pauli.toMatrix (correction M ℓ T rs) *ᵥ (memoryOperator hs rs *ᵥ ψ) = c • ψ ∧
      ‖c‖ = if rs = records hL hs 1 then 1 else 0

theorem restores_of_not_fails (hL : 2 ≤ L) {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ}
    {hs : List (List (Toric.Extraction.Fault L))} (hT : hs.length = T)
    (hz : ¬ CircuitFails M ℓ T (errorsOf hs))
    (hx : ¬ CircuitFails M ℓ T (errorsOf (dualHist hs))) : Restores hL M ℓ T hs := by
  intro ψ hψ rs
  obtain ⟨c, hc, h1⟩ := Toric.Extraction.memoryOperator_on_encoded hL hs 1 rs hψ
  rw [map_one, one_mulVec] at h1
  by_cases h : rs = records hL hs 1
  · rw [ite_eq_left h] at h1
    obtain ⟨a, ha⟩ := correction_mul_mem hL hT hz hx
    have h2 := StabCode.mem_codeSpace.1 hψ _ ha
    rw [map_mul, Pauli.toMatrix_scalar, smul_mul, one_mul, smul_mulVec, ← h, map_mul,
      ← mulVec_mulVec] at h2
    have hu : ‖Complex.I ^ a.val‖ = 1 := by simp
    have hne : Complex.I ^ a.val ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
    refine ⟨c * (Complex.I ^ a.val)⁻¹, ?_, by rw [ite_eq_left h, norm_mul, hc, norm_inv, hu]; simp⟩
    rw [h1, mulVec_smul, mul_smul]
    congr 1
    rw [eq_inv_smul_iff₀ hne]
    exact h2
  · rw [ite_eq_right h] at h1
    exact ⟨0, by rw [h1, mulVec_zero, zero_smul], by rw [ite_eq_right h, norm_zero]⟩

/-- **The physical memory fails** for the faulty locations `Φ` if some Pauli errors and wrong
readouts at these locations are not corrected. -/
def PhysicalFails (hL : 2 ≤ L) {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (Φ : Finset (Fin T × Slot L)) : Prop :=
  ∃ hs, At Φ hs ∧ ¬ Restores hL M ℓ T hs

/-- **Coherent errors**: if the memory does not fail for the locations `Φ`, it also restores every
encoded state, up to a scalar, after a superposition of Pauli errors at these locations. -/
theorem restores_superposition {hL : 2 ≤ L} {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ}
    {Φ : Finset (Fin T × Slot L)} (hΦ : ¬ PhysicalFails hL M ℓ Φ) {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (hs : ι → List (List (Toric.Extraction.Fault L))) (h : ∀ i ∈ s, At Φ (hs i))
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace)
    (rs : List (Anc L → F2)) :
    ∃ c : ℂ, Pauli.toMatrix (correction M ℓ T rs) *ᵥ
      ((∑ i ∈ s, a i • memoryOperator (hs i) rs) *ᵥ ψ) = c • ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨c, hc⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    have h1 : Restores hL M ℓ T (hs i) := by
      by_contra hno
      exact hΦ ⟨hs i, h i (mem_insert_self _ _), hno⟩
    obtain ⟨c', hc', -⟩ := h1 ψ hψ rs
    refine ⟨a i * c' + c, ?_⟩
    rw [sum_insert hi, add_mulVec, mulVec_add, hc, smul_mulVec, mulVec_smul, hc', smul_smul,
      add_smul]

/-! ### Probabilities -/

theorem layerOf_injective : Function.Injective layerOf := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Is it a location of the last waiting step? -/
def isFinal (s : Slot L) : Bool := match s with
  | .finalIdle _ => true
  | _ => false

theorem locOf_injective : Function.Injective fun l : Fin T × Slot L =>
    (locOf l, isFinal l.2) := by
  have he : ∀ e e' : Toric.Edge L, (edgeAt.symm e).1 = (edgeAt.symm e').1 →
      (edgeAt.symm e).2 = (edgeAt.symm e').2 → e = e' :=
    fun e e' h1 h2 => edgeAt.symm.injective (Prod.ext h1 h2)
  rintro ⟨t, a⟩ ⟨t', b⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rcases a with ((v | v) | e) | ⟨d, v | v⟩ | (v | v) | e | e <;>
    rcases b with ((w | w) | f) | ⟨d', w | w⟩ | (w | w) | f | f <;>
    simp only [locOf, isFinal, Prod.mk.injEq, reduceCtorEq, and_false, and_true, Op.idle.injEq,
      Op.starGate.injEq, Op.faceGate.injEq, EmbeddingLike.apply_eq_iff_eq, Bool.false_eq_true,
      Bool.true_eq_false] at h1 h2
  · rw [h1.1, h1.2]
  · rw [h1.1, h1.2]
  · rw [h1.1, he _ _ h1.2.1 h1.2.2]
  · rw [h1.1, h1.2.1, layerOf_injective h1.2.2]
  · rw [h1.1, h1.2.1, layerOf_injective h1.2.2]
  · rw [h1.1, h1.2]
  · rw [h1.1, h1.2]
  · rw [h1.1, he _ _ h1.2.1 h1.2.2]
  · rw [h1.1, he _ _ h1.2.1 h1.2.2]

open Classical in
/-- **One type of errors**: from noise of rate `p` on the physical locations to the frame
circuit. -/
theorem physical_fails_le {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ} {p r ε : ℝ}
    (hM : ∀ w : Finset (Fault 2 L T) → ℝ, IsLocalStochastic w (fun _ => r) →
      ∑ Φ with RunFails M ℓ (F2.indicator Φ), w Φ ≤ ε) (hp : 0 ≤ p) (hp1 : 2 * p ≤ 1) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hpr : 144 * (2 * p) ≤ r ^ 8) {w : Finset (Fin T × Slot L) → ℝ}
    (h : IsLocalStochastic w fun _ => p) :
    ∑ Φ with ∃ hs, At Φ hs ∧ CircuitFails M ℓ T (errorsOf hs), w Φ ≤ ε := by
  let supp : Fin T × Slot L → Finset (Loc L T) := fun l => {locOf l}
  have hsupp : ∀ Φ : Finset (Fin T × Slot L), Φ.biUnion supp = Φ.image locOf := by
    intro Φ; ext l; simp [mem_biUnion, supp, eq_comm]
  have hw : IsLocalStochastic (eventPathWeight supp w) fun _ => 2 * p := by
    refine h.pathWeight supp one_pos (fun _ => (card_singleton _).le) (by positivity)
      (fun l => ?_) (by positivity) hp1 (pow_one _).ge
    rw [sum_const, nsmul_eq_mul]
    gcongr
    norm_cast
    refine (card_le_card_of_injOn (t := (univ : Finset Bool)) (fun l => isFinal l.2)
      (fun _ _ => mem_univ _) fun a ha b hb hab => locOf_injective (Prod.ext ?_ hab)).trans
        (by simp)
    have h1 := mem_singleton.1 (mem_filter.1 ha).2
    have h2 := mem_singleton.1 (mem_filter.1 hb).2
    exact h1.symm.trans h2
  refine le_trans ?_ (circuit_fails_le hM (by positivity) hr hr1 hpr hw)
  rw [sum_eventPathWeight_filter supp w fun Φ => ∃ E, Compat Φ E ∧ CircuitFails M ℓ T E]
  refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
  obtain ⟨hs, h1, h2⟩ := (mem_filter.1 hΦ).2
  refine mem_filter.2 ⟨mem_univ _, errorsOf hs, ?_, h2⟩
  rw [hsupp]
  exact compat_errorsOf h1

open Classical in
/-- **A translation-invariant memory for the physical toric code.** For every `L ≥ 5000` there is
one machine without positions and without a clock, with at most `2 (log₂ L)²` bits for every site
and latency at most `L`, such that for every number `T` of rounds of the physical syndrome
extraction and all local stochastic noise of rate `exp(-A)`, `A ≥ 828`, on its locations: except
with probability `2 (T+1) L² exp(-A L^(1/7) / 63)`, two copies of the machine restore every encoded
state, for all Pauli errors at the faulty locations and all measured records. -/
theorem physical_invariant_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 828 ≤ A → ∀ w : Finset (Fin T × Slot L) → ℝ,
        IsLocalStochastic w (fun _ => Real.exp (-A)) →
          ∑ Φ with PhysicalFails (le_trans (by norm_num) hL) M ℓ Φ, w Φ ≤
            2 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 63))) := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := toric_invariant_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA w h => ?_⟩
  have hM := h3 T (A / 9) (by linarith)
  have hrate : 144 * (2 * Real.exp (-A)) ≤ Real.exp (-(A / 9)) ^ 8 := by
    have h4 : (288 : ℝ) ≤ Real.exp (A / 9) := by
      have := Real.add_one_le_exp (A / 9 / 2)
      have h5 : Real.exp (A / 9) = Real.exp (A / 9 / 2) * Real.exp (A / 9 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h5]
      nlinarith
    calc 144 * (2 * Real.exp (-A)) = 288 * Real.exp (-A) := by ring
      _ ≤ Real.exp (A / 9) * Real.exp (-A) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hr1 : Real.exp (-(A / 9)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hp1 : 2 * Real.exp (-A) ≤ 1 := by
    have := pow_le_one₀ (n := 8) (Real.exp_nonneg (-(A / 9))) hr1
    have := Real.exp_nonneg (-A)
    linarith
  have key := fun (w : Finset (Fin T × Slot L) → ℝ)
      (h : IsLocalStochastic w fun _ => Real.exp (-A)) =>
    physical_fails_le hM (Real.exp_nonneg _) hp1 (Real.exp_nonneg _) hr1 hrate h
  have g1 := key w h
  -- the `X` errors are the `Z` errors of the dual history
  have hbij : Function.Bijective (Prod.map id dualSlot : Fin T × Slot L → Fin T × Slot L) :=
    Finite.injective_iff_bijective.1 (Function.injective_id.prodMap dualSlot_injective)
  let σ := Equiv.ofBijective _ hbij
  have g2 := key _ (h.choose_at σ.symm σ.symm.injective
    (fun Φ => Φ.image (Prod.map id dualSlot)) fun Φ l hl => by
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
      have : σ.symm (Prod.map id dualSlot l') = l' := σ.symm_apply_apply l'
      rwa [this])
  rw [sum_pathPushWeight] at g2
  have e : A / 9 * (L : ℝ) ^ ((1 : ℝ) / 7) / 7 = A * (L : ℝ) ^ ((1 : ℝ) / 7) / 63 := by ring
  rw [e] at g1 g2
  rw [two_mul]
  refine le_trans ?_ (add_le_add g1 g2)
  rw [← sum_union_inter]
  refine le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
    fun Φ _ _ => h.nonneg Φ) (sum_nonneg fun Φ _ => h.nonneg Φ)
  obtain ⟨hs, hat, hf⟩ := (mem_filter.1 hΦ).2
  by_cases hz : CircuitFails M ℓ T (errorsOf hs)
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hs, hat, hz⟩)
  · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, dualHist hs, hat.dual, ?_⟩)
    by_contra hx
    exact hf (restores_of_not_fails _ hat.length_eq hz hx)

end LocalDecoder.Sweep.Circuit
