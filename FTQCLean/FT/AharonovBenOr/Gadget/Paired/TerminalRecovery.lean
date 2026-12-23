/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryBoundary
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CleanRecoveryIsometry

/-!
# Clean terminal correction after a noisy two-block SUM

Correct both output blocks without discarding either earlier recovery
workspace. The terminal factorization uses one coherent amplitude
array for all logical input/reference indices, including entangled
inputs on the two blocks.
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport RepeatedExtraction RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations QuantumCircuit

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p

/-- Both independent block words are read from the same addressed
Pauli. No phase variable is dropped when passing to their product. -/
theorem splitPauli {R : Type} (P : QuditPauli p (Wire I)) (ψ : R × W → ℂ) :
    onPair (QuditPauli.toMatrix P) ψ =
      QuditPauli.phaseChar p P.phase •
        onPair (QuditPauli.toMatrix
          (pairWeyl (fun i => P.x (none, i)) (fun i => P.z (none, i))
            (fun i => P.x (some (), i)) (fun i => P.z (some (), i)))) ψ := by
  let Q := pairWeyl (fun i => P.x (none, i)) (fun i => P.z (none, i))
    (fun i => P.x (some (), i)) (fun i => P.z (some (), i))
  have ex : Q.x = P.x := by
    funext ⟨j, i⟩
    cases j with
    | none => rfl
    | some j => cases j; rfl
  have ez : Q.z = P.z := by
    funext ⟨j, i⟩
    cases j with
    | none => rfl
    | some j => cases j; rfl
  funext ⟨r, w⟩
  change (QuditPauli.toMatrix P).mulVec (fun u => ψ (r, u)) w =
    QuditPauli.phaseChar p P.phase * (QuditPauli.toMatrix Q).mulVec (fun u => ψ (r, u)) w
  rw [pauli_mulVec, pauli_mulVec, ex, ez]
  simp [show Q.phase = 0 from rfl, mul_assoc]

theorem splitPauli_support {D : Finset I} {P : QuditPauli p (Wire I)}
    (hP : P.support ⊆ region D) (j : Option Unit) :
    wordSupport (fun i => P.x (j, i)) ⊆ D ∧ wordSupport (fun i => P.z (j, i)) ⊆ D := by
  constructor
  · intro i hi
    exact (mem_region D (j, i)).mp (hP (GenPauli.mem_support.mpr
      (Or.inl ((mem_wordSupport (fun k => P.x (j, k)) i).mp hi))))
  · intro i hi
    exact (mem_region D (j, i)).mp (hP (GenPauli.mem_support.mpr
      (Or.inr ((mem_wordSupport (fun k => P.z (j, k)) i).mp hi))))

section Terminal

variable {A B R S T F : Type} [Fintype A] [Fintype B]

/-- A one-block terminal certificate with a common logical-label
independent record amplitude for every admissible pair of errors. -/
structure LocalTerminal (Q E : Type) (D : Finset I) (C : Q → U → ℂ)
    (K : Matrix (E × U) U ℂ) where
  amp : U → U → E → ℂ
  evaluate : ∀ a z, wordSupport a ⊆ D → wordSupport z ⊆ D →
    ∀ q e u, K.mulVec (fun x => QuditPauli.phaseChar p (z ⬝ᵥ (x - a)) * C q (x - a))
      (e, u) = C q u * amp a z e

/-- All terminal records can carry coherence with one another and
with older records, but factor from the prescribed data/reference ket. -/
def terminalFactor (ψ : R × W → ℂ) : (S × T → ℂ) →ₗ[ℂ] ((R × (S × T)) × W → ℂ) where
  toFun η y := ψ (y.1.1, y.2) * η y.1.2
  map_add' a b := by
    funext y
    exact mul_add _ _ _
  map_smul' a b := by
    funext y
    exact mul_left_comm _ _ _

def applyLocalPairLinear (K : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ) :
    (R × W → ℂ) →ₗ[ℂ] ((R × (S × T)) × W → ℂ) where
  toFun := applyLocalPair K N
  map_add' a b := by
    funext y
    simp only [applyLocalPair, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c a := by
    funext y
    simp only [applyLocalPair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro x _
    ring

theorem onPair_pairWeyl_joinKets (C : A → U → ℂ) (D : B → U → ℂ)
    (ψ : R × (A × B) → ℂ) (a z b t : U) :
    onPair (QuditPauli.toMatrix (pairWeyl a z b t)) (joinKets C D ψ) =
      joinKets (fun q x => QuditPauli.phaseChar p (z ⬝ᵥ (x - a)) * C q (x - a))
        (fun q x => QuditPauli.phaseChar p (t ⬝ᵥ (x - b)) * D q (x - b)) ψ := by
  funext ⟨r, w⟩
  obtain ⟨u, v, rfl⟩ := wireWords_surjective w
  simp only [onPair_pairWeyl, joinKets_apply, mul_sum]
  apply sum_congr rfl
  intro ab _
  ring

theorem localTerminal_pairWeyl
    {C : A → U → ℂ} {D : B → U → ℂ} {DC DT : Finset I}
    {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ}
    (c : LocalTerminal A S DC C K) (d : LocalTerminal B T DT D N)
    (ψ : R × (A × B) → ℂ) {a z b t : U}
    (ha : wordSupport a ⊆ DC) (hz : wordSupport z ⊆ DC)
    (hb : wordSupport b ⊆ DT) (ht : wordSupport t ⊆ DT) :
    applyLocalPair K N (onPair (QuditPauli.toMatrix (pairWeyl a z b t)) (joinKets C D ψ)) =
      terminalFactor (joinKets C D ψ) (fun y => c.amp a z y.1 * d.amp b t y.2) := by
  rw [onPair_pairWeyl_joinKets]
  funext ⟨⟨r, s, k⟩, w⟩
  obtain ⟨u, v, rfl⟩ := wireWords_surjective w
  rw [applyLocalPair_joinKets]
  simp only [c.evaluate a z ha hz, d.evaluate b t hb ht, terminalFactor,
    LinearMap.coe_mk, AddHom.coe_mk, joinKets_apply, sum_mul]
  apply sum_congr rfl
  intro ab _
  ring

theorem localTerminals_correctSpan
    {C : A → U → ℂ} {D : B → U → ℂ} {DC DT E : Finset I}
    {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ}
    (c : LocalTerminal A S DC C K) (d : LocalTerminal B T DT D N)
    (hC : E ⊆ DC) (hD : E ⊆ DT) (ψ : R × (A × B) → ℂ)
    {v : R × W → ℂ} (hv : v ∈ pairSpan E (joinKets C D ψ)) :
    applyLocalPair K N v ∈ (terminalFactor (S := S) (T := T) (joinKets C D ψ)).range := by
  change v ∈ (terminalFactor (S := S) (T := T) (joinKets C D ψ)).range.comap
    (applyLocalPairLinear K N)
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨P, hP, rfl⟩
  change applyLocalPairLinear K N (onPair (QuditPauli.toMatrix P) (joinKets C D ψ)) ∈
    (terminalFactor (joinKets C D ψ)).range
  rw [splitPauli, map_smul]
  apply Submodule.smul_mem
  obtain ⟨ha, hz⟩ := splitPauli_support hP none
  obtain ⟨hb, ht⟩ := splitPauli_support hP (some ())
  change applyLocalPair K N _ ∈ (terminalFactor (joinKets C D ψ)).range
  rw [localTerminal_pairWeyl c d ψ (ha.trans hC) (hz.trans hC) (hb.trans hD) (ht.trans hD)]
  exact LinearMap.mem_range_self _ _

/-- Previous physical workspaces need not be independent of either
terminal workspace. The factorization is for their joint record. -/
theorem localTerminals_correctRecordedSpan
    {C : A → U → ℂ} {D : B → U → ℂ} {DC DT E : Finset I}
    {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ}
    (c : LocalTerminal A S DC C K) (d : LocalTerminal B T DT D N)
    (hC : E ⊆ DC) (hD : E ⊆ DT) (ψ : R × (A × B) → ℂ)
    {v : (R × F) × W → ℂ} (hv : RecordedPairSpan E (joinKets C D ψ) v) :
    ∃ η : F → S × T → ℂ, ∀ r f s t w,
      applyLocalPair K N v (((r, f), (s, t)), w) =
        joinKets C D ψ (r, w) * η f (s, t) := by
  classical
  have h (f : F) := localTerminals_correctSpan c d hC hD ψ (hv f)
  choose η hη using h
  refine ⟨η, ?_⟩
  intro r f s t w
  exact (congrFun (hη f) ((r, (s, t)), w)).symm

end Terminal


section PhysicalTerminal

noncomputable local instance terminalEnvFintype : Fintype Env := inferInstance

/-- Parameters of one actual fault-free correction of a block.
The target states and reserves are the native, already loaded ones. -/
structure TerminalBlock (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] where
  bitCode : LinearCode (ZMod p) I
  phaseCode : LinearCode (ZMod p) I
  bitRadius : ℕ
  phaseRadius : ℕ
  bitSchedule : Schedule I
  phaseSchedule : Schedule I
  weights : I → (ZMod p)ˣ
  bitReserve : RepeatedExtraction.Word I p
  phaseReserve : RepeatedExtraction.Word I p

noncomputable def TerminalBlock.run {R : Type} (b : TerminalBlock I p) :
    (R × U → ℂ) →ₗ[ℂ] ((R × (Env × Env)) × U → ℂ) :=
  keepBothEarlier.comp (cleanWeylKet b.bitCode b.phaseCode b.bitRadius b.phaseRadius
    b.bitSchedule b.phaseSchedule b.weights b.bitReserve b.phaseReserve)

theorem TerminalBlock.run_slice {R : Type} (b : TerminalBlock I p)
    (ψ : R × U → ℂ) (r : R) (u : U) (k : Env × Env) :
    b.run ψ ((r, k), u) = b.run (fun y : Unit × U => ψ (r, y.2)) (((), k), u) := rfl


theorem TerminalBlock.run_jointPair {R : Type} [Fintype R] (b : TerminalBlock I p)
    (v w : R × U → ℂ) : jointPair (b.run v) (b.run w) = jointPair v w := by
  simp only [TerminalBlock.run, LinearMap.comp_apply, keepBothEarlier_jointPair,
    cleanWeylKet_jointPair]


noncomputable def TerminalBlock.matrix (b : TerminalBlock I p) :
    Matrix ((Env × Env) × U) U ℂ :=
  LinearMap.toMatrix' {
    toFun := fun f y => b.run (fun a : Unit × U => f a.2) (((), y.1), y.2)
    map_add' := by
      intro f g
      funext y
      exact congrFun (map_add b.run (fun a : Unit × U => f a.2)
        (fun a : Unit × U => g a.2)) (((), y.1), y.2)
    map_smul' := by
      intro c f
      funext y
      exact congrFun (map_smul b.run c (fun a : Unit × U => f a.2)) (((), y.1), y.2) }

theorem TerminalBlock.matrix_eval {R : Type} (b : TerminalBlock I p)
    (ψ : R × U → ℂ) (r : R) (u : U) (k : Env × Env) :
    b.matrix.mulVec (fun x => ψ (r, x)) (k, u) = b.run ψ ((r, k), u) := by
  rw [b.run_slice ψ r u k, TerminalBlock.matrix, LinearMap.toMatrix'_mulVec]
  rfl



theorem TerminalBlock.matrix_crossPair (b : TerminalBlock I p) (v w : U → ℂ) :
    (∑ k : (Env × Env) × U, star (b.matrix.mulVec v k) * b.matrix.mulVec w k) =
      ∑ x : U, star (v x) * w x := by
  have h := b.run_jointPair (fun y : Unit × U => v y.2) (fun y : Unit × U => w y.2)
  simp only [jointPair, slicePair, Fintype.sum_prod_type, Fintype.sum_unique] at h
  rw [Fintype.sum_prod_type]
  simp_rw [b.matrix_eval (fun y : Unit × U => v y.2) (),
    b.matrix_eval (fun y : Unit × U => w y.2) ()]
  simpa only [Fintype.sum_prod_type] using h


/-- The two terminal matrices run the actual control and target
recoveries, with the full control record and word passed as
spectators of the target recovery. -/
theorem terminalMatrices_run {R : Type} (c d : TerminalBlock I p)
    (ψ : R × W → ℂ) (r : R) (s t : Env × Env) (u v : U) :
    applyLocalPair c.matrix d.matrix ψ ((r, (s, t)), wireWords u v) =
      d.run (fun y : (R × (Env × Env) × U) × U =>
        c.run (fun x : (R × U) × U => ψ (x.1.1, wireWords x.2 x.1.2))
          (((y.1.1, y.2), y.1.2.1), y.1.2.2)) (((r, s, u), t), v) := by
  rw [applyLocalPair_targetAfterControl]
  rw [← d.matrix_eval]
  congr 1
  funext y
  rw [← c.matrix_eval]



/-- No branch is selected by the output corrections. Their joint
pairing preserves the input pairing, even for a bad incoming history. -/
theorem terminalMatrices_slicePair {R : Type} (c d : TerminalBlock I p)
    (ψ φ : R × W → ℂ) (r r' : R) :
    (∑ su : (Env × Env) × U, ∑ tv : (Env × Env) × U,
      star (applyLocalPair c.matrix d.matrix ψ ((r, (su.1, tv.1)), wireWords su.2 tv.2)) *
      applyLocalPair c.matrix d.matrix φ ((r', (su.1, tv.1)), wireWords su.2 tv.2)) =
      ∑ u : U, ∑ v : U, star (ψ (r, wireWords u v)) * φ (r', wireWords u v) := by
  simp_rw [applyLocalPair_targetAfterControl]
  simp_rw [d.matrix_crossPair]
  rw [sum_comm]
  simp_rw [c.matrix_crossPair]
  exact sum_comm



noncomputable local instance terminalDoubleEnvFintype : Fintype (Env × Env) := inferInstance

/-- A fixed incoming history can be subnormalized. When the reference
ket is normalized, the joint terminal record carries exactly the
incoming mass, not a product of two independently assigned weights. -/
theorem terminalMatrices_factoredMass {R : Type} [Fintype R]
    (c d : TerminalBlock I p) (ψ v : R × W → ℂ)
    (η : (Env × Env) × (Env × Env) → ℂ)
    (hv : ∀ r s t u, applyLocalPair c.matrix d.matrix v ((r, (s, t)), u) =
      ψ (r, u) * η (s, t))
    (hψ : (∑ r : R, ∑ u : U, ∑ w : U, star (ψ (r, wireWords u w)) *
      ψ (r, wireWords u w)) = 1) :
    (∑ s : Env × Env, ∑ t : Env × Env, star (η (s, t)) * η (s, t)) =
      ∑ r : R, ∑ u : U, ∑ w : U, star (v (r, wireWords u w)) * v (r, wireWords u w) := by
  let G (r : R) (u w : U) := star (ψ (r, wireWords u w)) * ψ (r, wireWords u w)
  let J (s t : Env × Env) := star (η (s, t)) * η (s, t)
  have h (r : R) :=
    terminalMatrices_slicePair c d v v r r
  have heq (r : R) (su tv : (Env × Env) × U) :
      star (applyLocalPair c.matrix d.matrix v
        ((r, (su.1, tv.1)), wireWords su.2 tv.2)) *
        applyLocalPair c.matrix d.matrix v
          ((r, (su.1, tv.1)), wireWords su.2 tv.2) =
        J su.1 tv.1 * G r su.2 tv.2 := by
    simp only [hv, star_mul, J, G]
    ring
  simp_rw [heq] at h
  simp only [Fintype.sum_prod_type (α₁ := Env × Env) (α₂ := U)] at h
  have comm (r : R) (s : Env × Env) :
      (∑ u : U, ∑ t : Env × Env, ∑ w : U, J s t * G r u w) =
        ∑ t : Env × Env, ∑ u : U, ∑ w : U, J s t * G r u w := sum_comm
  simp_rw [comm, ← mul_sum] at h
  have hr (r : R) :
      (∑ s : Env × Env, ∑ t : Env × Env, J s t) * (∑ u : U, ∑ w : U, G r u w) =
        ∑ u : U, ∑ w : U, star (v (r, wireWords u w)) * v (r, wireWords u w) := by
    simpa only [sum_mul] using h r
  have h' := sum_congr (s₁ := (univ : Finset R)) rfl fun r _ => hr r
  rw [← mul_sum, show (∑ r : R, ∑ u : U, ∑ w : U, G r u w) = 1 from hψ, mul_one] at h'
  exact h'


/-- The encoded family must live in the two specified code frames.
These are tests on each physical codeword and its Fourier image, not
on the probabilities of recording any particular syndrome. -/
structure TerminalBlock.Fits {Q : Type} (b : TerminalBlock I p) (D : Finset I)
    (C : Q → U → ℂ) : Prop where
  bitBudget : D.card ≤ b.bitRadius
  phaseBudget : D.card ≤ b.phaseRadius
  bitDistance : ((2 * b.bitRadius + 1 : ℕ) : ℕ∞) ≤
    ClassicalCode.minDist (b.bitCode : Set U)
  phaseDistance : ((2 * b.phaseRadius + 1 : ℕ) : ℕ∞) ≤
    ClassicalCode.minDist (b.phaseCode : Set U)
  bitSupport : ∀ q u, C q u ≠ 0 → u ∈ b.bitCode
  phaseSupport : ∀ q u, (weightedFourierCircuit p b.weights).op.mulVec (C q) u ≠ 0 →
    u ∈ b.phaseCode

noncomputable def TerminalBlock.certificate {Q : Type} (b : TerminalBlock I p)
    {D : Finset I} {C : Q → U → ℂ} (fit : b.Fits D C) :
    LocalTerminal Q (Env × Env) D C b.matrix where
  amp a z y := idealSpectator b.bitCode b.bitRadius a b.bitReserve y.1 *
    idealSpectator b.phaseCode b.phaseRadius (weightedFourierPhaseShift p b.weights z)
      b.phaseReserve y.2
  evaluate := by
    intro a z ha hz q k u
    let ψ : Q × U → ℂ := fun y => C y.1 y.2
    have ba : hammingNorm a ≤ b.bitRadius := (hammingNorm_eq_support_card a).trans_le
      ((card_le_card ha).trans fit.bitBudget)
    have bz : hammingNorm z ≤ b.phaseRadius := (hammingNorm_eq_support_card z).trans_le
      ((card_le_card hz).trans fit.phaseBudget)
    have da : ((2 * hammingNorm a + 1 : ℕ) : ℕ∞) ≤ ((2 * b.bitRadius + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (show 2 * hammingNorm a + 1 ≤ 2 * b.bitRadius + 1 by omega)
    have dz : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ((2 * b.phaseRadius + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (show 2 * hammingNorm z + 1 ≤ 2 * b.phaseRadius + 1 by omega)
    change b.matrix.mulVec (fun x => dataWeyl a z ψ (q, x)) (k, u) = _
    rw [b.matrix_eval (dataWeyl a z ψ), TerminalBlock.run, LinearMap.comp_apply]
    rw [cleanWeylKet_dataWeyl b.bitCode b.phaseCode b.bitRadius b.phaseRadius b.bitSchedule
      b.phaseSchedule b.weights a z b.bitReserve b.phaseReserve ba bz (da.trans fit.bitDistance)
      (dz.trans fit.phaseDistance) ψ (fun y => fit.bitSupport y.1 y.2)
      (fun y => fit.phaseSupport y.1 y.2)]
    have h := (outputSplit (I := I) (p := p)).apply_symm_apply (u, k.2)
    change ψ (q, (outputSplit (outputSplit.symm (u, k.2))).1) *
      (idealSpectator b.bitCode b.bitRadius a b.bitReserve k.1 *
        idealSpectator b.phaseCode b.phaseRadius (weightedFourierPhaseShift p b.weights z)
          b.phaseReserve (outputSplit (outputSplit.symm (u, k.2))).2) = _
    rw [h]

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
/-- Entrywise trace of the terminal output, including cross terms
between separately certified histories of the same input. -/
theorem retainedFactor_trace {R S : Type} [Fintype S]
    (ψ φ : R × W → ℂ) (v w : (R × S) × W → ℂ) (η ξ : S → ℂ)
    (hv : ∀ r s u, v ((r, s), u) = ψ (r, u) * η s)
    (hw : ∀ r s u, w ((r, s), u) = φ (r, u) * ξ s)
    (r r' : R) (u u' : W) :
    (∑ s : S, v ((r, s), u) * star (w ((r', s), u'))) =
      (∑ s : S, η s * star (ξ s)) * (ψ (r, u) * star (φ (r', u'))) := by
  simp only [sum_mul, hv, hw, star_mul]
  apply sum_congr rfl
  intro s _
  ring


set_option maxHeartbeats 800000 in
-- The dependent polynomial-code and recovery-workspace indices need extra elaboration.
/-- In a fixed rectangular history, clean physical output corrections
recover the ideal encoded SUM before any of the older or terminal
records are erased. The residual footprint is charged on both blocks. -/
theorem history_then_cleanTerminals
    {R S T L M : Type} [Finite R] [Fintype L] [Fintype M]
    {order : List I} (H : History order p)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ} {DC DT : Finset I}
    (c : LocalResponse (ZMod p) S L DC (polynomialLabelKet α hα₀ degree) K)
    (d : LocalResponse (ZMod p) T M DT (polynomialLabelKet α hα₀ degree) N)
    (c' d' : TerminalBlock I p)
    (hc : c'.Fits ((DC ∪ DT) ∪ H.faultColumns) (polynomialLabelKet α hα₀ degree))
    (hd : d'.Fits ((DC ∪ DT) ∪ H.faultColumns) (polynomialLabelKet α hα₀ degree))
    (ψ : R × (ZMod p × ZMod p) → ℂ) :
    let out := encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))
    let v := onPair (evalHistory H.steps) (applyLocalPair K N (encodedPair α hα₀ degree ψ))
    ∃ η : (S × T) → (Env × Env) × (Env × Env) → ℂ, ∀ r f s t w,
      applyLocalPair c'.matrix d'.matrix v (((r, f), (s, t)), w) =
        out (r, w) * η f (s, t) := by
  intro out v
  have hv := history_localResponses_encodedHandoff H hn hall α hα₀ degree c d ψ
  exact localTerminals_correctRecordedSpan (c'.certificate hc) (d'.certificate hd)
    (Subset.rfl) (Subset.rfl) (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))) hv

end PhysicalTerminal

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
