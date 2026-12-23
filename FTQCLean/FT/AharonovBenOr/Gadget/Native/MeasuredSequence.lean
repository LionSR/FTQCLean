/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.AdaptiveSequence
import FTQCLean.FT.AharonovBenOr.Gadget.Native.MeasurementPorts

/-!
# Measured reference instrument of the adaptive polynomial sequence

There is a single initial polynomial encoding. The physical response is
defined directly from that input and the executed Kraus operators.
Relabeling its columns by the intended logical output is proved valid by
a change of summation variables and used only in the proof.
-/

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {A : Type} [DecidableEq A] {R : Type}
  {t : ℕ}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

/-- Label of the input column which ideally yields q after t SUMs. -/
def origin (p : ℕ) (t : ℕ) : Equiv.Perm (ZMod p × ZMod p) :=
  (⟨fun q => (q.1, q.2 - q.1), fun q => (q.1, q.2 + q.1),
    fun _ => Prod.ext rfl (sub_add_cancel _ _), fun _ => Prod.ext rfl (add_sub_cancel_right _ _)⟩ :
    Equiv.Perm (ZMod p × ZMod p)) ^ t

theorem logical_apply (t : ℕ) (ψ : R × Q → ℂ) (r : R) (q : Q) :
    (sumLabels^[t] ψ) (r, q) = ψ (r, origin p t q) := by
  induction t generalizing q with
  | zero => simp [origin]
  | succ t ih =>
    rw [Function.iterate_succ_apply', sumLabels, ih]
    unfold origin
    rw [pow_succ]
    rfl

theorem logical_probe (t : ℕ) :
    sumLabels^[t] (fun y : Q × Q => identityProbe p (origin p t y.1, y.2)) =
      identityProbe p := by
  funext ⟨r, q⟩
  rw [logical_apply]
  simp [identityProbe, (origin p t).injective.eq_iff]

theorem logical_mass [Fintype R] (ψ : R × Q → ℂ) :
    (∑ r, ∑ q, (sumLabels^[t] ψ) (r, q) * star ((sumLabels^[t] ψ) (r, q))) =
      ∑ r, ∑ q, ψ (r, q) * star (ψ (r, q)) := by
  apply sum_congr rfl
  intro r _
  simp only [logical_apply]
  exact Equiv.sum_comp (origin p t) (fun q => ψ (r, q) * star (ψ (r, q)))

omit [DecidableEq I] in
theorem degree_lt : f.degree < Fintype.card I := by rw [f.length]; omega

variable (c : Fin t → f.Clock w ↪ A) (F : Finset A) (d : f.Controller t c F)

/-- Encode first, then execute the whole adaptive sequence. -/
def encoded (a : (f.sequence c F d).Index) : Matrix W Q ℂ :=
  (f.sequence c F d).op a * readoutCode f.points f.nz f.degree

theorem encoded_complete :
    ∑ a, (f.encoded c F d a)ᴴ * f.encoded c F d a = 1 := by
  let V := readoutCode f.points f.nz f.degree
  let K := f.sequence c F d
  have ht : ∑ a, (K.op a)ᴴ * K.op a = 1 := f.sequence_tp c F d
  calc
    _ = Vᴴ * (∑ a, (K.op a)ᴴ * K.op a) * V := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun a _ => ?_
      simp only [encoded, K, V, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [ht, Matrix.mul_one]; exact readoutCode_isometry _ f.inj _ f.degree_lt

def reindexed (a : (f.sequence c F d).Index) : Matrix W Q ℂ :=
  (f.encoded c F d a).submatrix id (origin p t)

theorem reindexed_complete :
    ∑ a, (f.reindexed c F d a)ᴴ * f.reindexed c F d a = 1 := by
  ext i j
  have h := congrArg (fun M : Matrix Q Q ℂ => M (origin p t i) (origin p t j))
    (f.encoded_complete c F d)
  simpa only [reindexed, Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, (origin p t).injective.eq_iff] using h

/-- A simultaneous probe of all input columns. This rules out
different unobserved scalar choices for different logical inputs. -/
theorem reindexed_span (h : f.Good c F) :
    RecordedPairSpan (f.outgoing c F ∅) (f.code (identityProbe p))
      (applyReadoutResponse (fun a => f.reindexed c F d a) (identityProbe p)) := by
  intro a
  let ψ := fun y : Q × Q => identityProbe p (origin p t y.1, y.2)
  have he : (fun y : Q × W =>
      applyReadoutResponse (fun a => f.reindexed c F d a) (identityProbe p) ((y.1, a), y.2)) =
      onPair ((f.sequence c F d).op a) (f.code ψ) := by
    funext ⟨j, x⟩
    refine (applyReadoutResponse_probe (fun b y q => f.reindexed c F d b y q) j a x).trans ?_
    change (f.encoded c F d a) x (origin p t j) =
      ((f.sequence c F d).op a).mulVec (fun y => f.code ψ (j, y)) x
    have hc (y : W) : f.code ψ (j, y) =
        readoutCode f.points f.nz f.degree y (origin p t j) :=
      encodedPair_probe_eq_readoutCode f.points f.nz f.degree (origin p t j) y
    simp only [hc, encoded, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hs := f.sequence_span c F d a (D := ∅) (by simp) h ψ (ideal_mem ∅ (f.code ψ))
  have hl : sumLabels^[t] ψ = identityProbe p := logical_probe t
  rw [hl] at hs
  rw [he]
  exact hs

variable (s : ReadClock I p A) (l : ReadDevices s F)

/-- Actual response including the final quantum measurement ports. -/
def measured (a : (f.sequence c F d).Index × (terminal s F l).Outcome) : Matrix W Q ℂ :=
  (terminal s F l).operator a.2 * f.encoded c F d a.1

theorem measured_complete :
    ∑ a, (f.measured c F d s l a)ᴴ * f.measured c F d s l a = 1 :=
  kraus_conditional_gram (f.encoded c F d) (fun _ => (terminal s F l).operator)
    (f.encoded_complete c F d) (fun _ => (terminal s F l).operator_complete)

theorem reindex_evaluation (ψ : R × Q → ℂ) :
    applyReadoutResponse (fun a => f.measured c F d s l a) ψ =
      applyReadoutResponse (fun a : (f.sequence c F d).Index × (terminal s F l).Outcome =>
        (terminal s F l).operator a.2 * f.reindexed c F d a.1) (sumLabels^[t] ψ) := by
  funext y
  unfold applyReadoutResponse
  rw [← Equiv.sum_comp (origin p t)]
  apply sum_congr rfl
  intro q _
  rw [logical_apply]
  rfl

/-- One measured subnormalized reference block per reported label.
Neither the recovery records nor failed draws are filtered out. -/
def blocks (ψ : R × Q → ℂ) : Q → Matrix R R ℂ :=
  decodedReferenceBlock f.points f.degree l.transfer
    (applyReadoutResponse (fun a => f.measured c F d s l a) ψ)

theorem blocks_positive (ψ : R × Q → ℂ) (q : Q) :
    (f.blocks c F d s l ψ q).PosSemidef :=
  decodedReferenceBlock_posSemidef _ _ _ _ _

theorem blocks_trace [Fintype R] (ψ : R × Q → ℂ) :
    (∑ q, (f.blocks c F d s l ψ q).trace) =
      ∑ r, ∑ q, ψ (r, q) * star (ψ (r, q)) :=
  decodedReferenceBlock_totalTrace f.points f.degree l.transfer (f.measured c F d s l)
    (f.measured_complete c F d s l) ψ

/-- Exact, unnormalized logical/reference readout on every good
physical draw. This includes all possible intermediate Kraus records. -/
theorem blocks_good (h : f.Good c F) (hq : (hits s.quantum F).card ≤ f.budget)
    (hc : (hits s.classical F).card ≤ f.budget) (ψ : R × Q → ℂ) (q : Q) :
    f.blocks c F d s l ψ q = idealOutput (fun r => (sumLabels^[t] ψ) (r, q)) := by
  rw [blocks, f.reindex_evaluation]
  exact nativeSuffix_of_recordedResponse (terminal s F l) f.points f.inj f.nz f.degree_lt
    l.transfer sensor_clean (terminal_faults s F l)
    (read_distance s F l f (f.outgoing_card c F (D := ∅) (by simp) h) hq hc)
    (f.reindexed c F d) (f.reindexed_complete c F d) (f.reindexed_span c F d h) _ q

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
