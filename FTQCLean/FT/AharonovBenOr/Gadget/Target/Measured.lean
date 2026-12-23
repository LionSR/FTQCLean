/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.AdaptiveSequence

/-!
# Measured reference instrument with live verified factories

Decoding annihilates each wrong column on the entire linear span of
bounded-weight outputs, even if different summands have no common
support. Completeness, including the factory and detector outcomes,
then fixes each absolute reference block.
-/

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {G : Bool → Type} [∀ b, Fintype (G b)]
  {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

variable (s : ReadClock I p A) (F : Finset A) (l : ReadDevices s F)

theorem read_tier (hq : (hits s.quantum F).card ≤ f.budget)
    (hc : (hits s.classical F).card ≤ f.budget)
    (u : (terminal s F l).Outcome) {v : Q × W → ℂ}
    (hv : v ∈ tier f.budget (f.code (identityProbe p)))
    {raw report : W} (hk : l.transfer.weight raw report ≠ 0)
    (q : Q) (hne : q ≠ reportedPairLabel f.points f.degree report) :
    onPair ((terminal s F l).operator u) v (q, raw) = 0 := by
  let L : (Q × W → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (q, raw)).comp (onPair ((terminal s F l).operator u))
  have hs : tier f.budget (f.code (identityProbe p)) ≤ LinearMap.ker L := by
    unfold tier
    refine iSup_le ?_
    intro D y hy
    have hh := terminalHistory_copy_of_faultPorts ((terminal s F l).steps u)
      (by rw [NativeKrausPattern.steps_schedule]; exact sensor_clean)
      (terminal_faults s F l u)
    exact readoutCopyOutside_afterSpan f.points f.inj f.nz f.degree_lt
      (read_distance s F l f D.property hq hc) l.transfer _ hh hy hk q hne
  exact hs hv

variable (c : Fin t → f.SuppliedClock w G ↪ A) (d : f.Program t c F)

/-- Encode first, then execute the whole adaptive sequence. -/
def loadedCode (a : (f.execute c F d).Index) : Matrix W Q ℂ :=
  (f.execute c F d).op a * readoutCode f.points f.nz f.degree

theorem loadedCode_complete :
    ∑ a, (f.loadedCode F c d a)ᴴ * f.loadedCode F c d a = 1 := by
  let V := readoutCode f.points f.nz f.degree
  let K := f.execute c F d
  have ht : ∑ a, (K.op a)ᴴ * K.op a = 1 := f.execute_tp c F d
  calc
    _ = Vᴴ * (∑ a, (K.op a)ᴴ * K.op a) * V := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun a _ => ?_
      simp only [loadedCode, K, V, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [ht, Matrix.mul_one]; exact readoutCode_isometry _ f.inj _ f.degree_lt

def shiftedResponse (a : (f.execute c F d).Index) : Matrix W Q ℂ :=
  (f.loadedCode F c d a).submatrix id (origin p t)

theorem shiftedResponse_complete :
    ∑ a, (f.shiftedResponse F c d a)ᴴ * f.shiftedResponse F c d a = 1 := by
  ext i j
  have h := congrArg (fun M : Matrix Q Q ℂ => M (origin p t i) (origin p t j))
    (f.loadedCode_complete F c d)
  simpa only [shiftedResponse, Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, (origin p t).injective.eq_iff] using h

/-- A simultaneous probe of all input columns. This rules out
different unobserved scalar choices for different logical inputs. -/
theorem shiftedResponse_tier (h : f.Within c F) :
    ∀ a : (f.execute c F d).Index, (fun y : Q × W => f.shiftedResponse F c d a y.2 y.1) ∈
      tier f.budget (f.code (identityProbe p)) := by
  intro a
  let ψ := fun y : Q × Q => identityProbe p (origin p t y.1, y.2)
  have he : (fun y : Q × W => f.shiftedResponse F c d a y.2 y.1) =
      onPair ((f.execute c F d).op a) (f.code ψ) := by
    funext ⟨j, x⟩
    change (f.loadedCode F c d a) x (origin p t j) =
      ((f.execute c F d).op a).mulVec (fun y => f.code ψ (j, y)) x
    have hc (y : W) : f.code ψ (j, y) =
        readoutCode f.points f.nz f.degree y (origin p t j) :=
      encodedPair_probe_eq_readoutCode f.points f.nz f.degree (origin p t j) y
    simp only [hc, loadedCode, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hs := f.execute_tier c F d a h ψ (tier_ideal _ _)
  have hl : sumLabels^[t] ψ = identityProbe p := logical_probe t
  rw [hl] at hs
  rw [he]
  exact hs

/-- Actual response including the final quantum measurement ports. -/
def physicalRead (a : (f.execute c F d).Index × (terminal s F l).Outcome) : Matrix W Q ℂ :=
  (terminal s F l).operator a.2 * f.loadedCode F c d a.1

theorem physicalRead_complete :
    ∑ a, (f.physicalRead s F l c d a)ᴴ * f.physicalRead s F l c d a = 1 :=
  kraus_conditional_gram (f.loadedCode F c d) (fun _ => (terminal s F l).operator)
    (f.loadedCode_complete F c d) (fun _ => (terminal s F l).operator_complete)

theorem origin_change (ψ : R × Q → ℂ) :
    applyReadoutResponse (fun a => f.physicalRead s F l c d a) ψ =
      applyReadoutResponse (fun a : (f.execute c F d).Index × (terminal s F l).Outcome =>
        (terminal s F l).operator a.2 * f.shiftedResponse F c d a.1) (sumLabels^[t] ψ) := by
  funext y
  unfold applyReadoutResponse
  rw [← Equiv.sum_comp (origin p t)]
  apply sum_congr rfl
  intro q _
  rw [logical_apply]
  rfl

/-- One measured subnormalized reference block per reported label.
Neither the recovery records nor failed draws are filtered out. -/
def outputBlocks (ψ : R × Q → ℂ) : Q → Matrix R R ℂ :=
  decodedReferenceBlock f.points f.degree l.transfer
    (applyReadoutResponse (fun a => f.physicalRead s F l c d a) ψ)

theorem outputBlocks_positive (ψ : R × Q → ℂ) (q : Q) :
    (f.outputBlocks s F l c d ψ q).PosSemidef :=
  decodedReferenceBlock_posSemidef _ _ _ _ _

theorem outputBlocks_trace [Fintype R] (ψ : R × Q → ℂ) :
    (∑ q, (f.outputBlocks s F l c d ψ q).trace) =
      ∑ r, ∑ q, ψ (r, q) * star (ψ (r, q)) :=
  decodedReferenceBlock_totalTrace f.points f.degree l.transfer (f.physicalRead s F l c d)
    (f.physicalRead_complete s F l c d) ψ

/-- Exact, unnormalized logical/reference readout on every good
physical draw. This includes all possible intermediate Kraus records. -/
theorem outputBlocks_good (h : f.Within c F) (hq : (hits s.quantum F).card ≤ f.budget)
    (hc : (hits s.classical F).card ≤ f.budget) (ψ : R × Q → ℂ) (q : Q) :
    f.outputBlocks s F l c d ψ q = idealOutput (fun r => (sumLabels^[t] ψ) (r, q)) := by
  rw [outputBlocks, f.origin_change]
  apply decodedReferenceBlock_eq_ideal_of_support
  · intro a raw report hk j hj
    have hz := f.read_tier s F l hq hc a.2 (f.shiftedResponse_tier F c d h a.1) hk j hj
    exact hz
  · exact readoutBasisComplete_appendNative (terminal s F l) (f.shiftedResponse F c d)
      (f.shiftedResponse_complete F c d)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
