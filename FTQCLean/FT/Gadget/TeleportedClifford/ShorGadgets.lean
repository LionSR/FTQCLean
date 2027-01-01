/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.ShorEC

/-!
# Error correction, storage and measurement gadgets of Theorem 13.3

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 (§13.3). The
theorem uses "error correction by Theorem 12.3 or 12.6": Shor error correction, or Knill error
correction. Both are defined for every stabilizer code correcting `t` errors, so the gadgets of
the protocol are stated for an arbitrary family of fault-tolerant error-correction gadgets, one
for each stabilizer code, and Shor and Knill error correction are two such families.

* The storage gadget of the book is a wait location on every qubit of the block for each time
  step. Here it has any number `m` of time steps.
* The measurement gadget is the sequential measurement of the logical `Z̄_j` by verified cat
  states (Theorem 12.1, Lemma 13.5), interleaved with the error correction of the family.

## Main definitions

* `StabProtocol.Multi.Magic133.Det.ECFamily`: a fault-tolerant error-correction gadget for every
  stabilizer code; `shorEC` (Theorem 12.3 with verified cat states) and `knillEC` (Theorem 12.6).
* `StabProtocol.Multi.Magic133.Det.waitGadget`: storage of `m` time steps.
* `StabProtocol.Multi.Magic133.Det.ECMeasBranch`: the branches of the measurement gadget.

## Main statements

* `StabProtocol.Multi.Magic133.Det.waitGadget_isFTGate`: storage is a fault-tolerant identity.
* `StabProtocol.Multi.Magic133.Det.ECMeasBranch.isFTMeas`: the measurement gadget is
  fault-tolerant with every family of error-correction gadgets.
-/

open Finset Matrix QCode CliffordCat

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared VerPrepared
open PauliFrame.CatMeasCircuit (repProd)
open VerifiedCatChain (descProd)

/-! ### Families of error-correction gadgets -/

/-- **A fault-tolerant error-correction gadget for every stabilizer code** correcting `t`
errors: for each code a family of Kraus branches with their numbers of faults, all satisfying the
error-correction properties (Definitions 10.17 and 10.18) relative to the ideal decoder of every
frame of least weight. -/
structure ECFamily (t : ℕ) where
  /-- The gadget of a code. -/
  gadget : ∀ {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q], StabCode Q →
    BranchGadget (Matrix (Q → F2) (Q → F2) ℂ)
  /-- The gadget of every code of distance at least `2 t + 1` is fault-tolerant. -/
  isFTEC : ∀ {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {T : StabCode Q}
    {lam κ : Type} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] (F : T.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : T.DistGE (2 * t + 1))
    (b : (gadget T).Branch),
      (F.toIdealDecoder z hMin hd).IsFTEC ((gadget T).op b) ((gadget T).faults b)

/-- **Shor error correction** (Theorem 12.3): cat-state measurements of the generators of the
stabilizer, with every cat state prepared and verified inside the gadget. -/
noncomputable def shorEC (t : ℕ) : ECFamily t where
  gadget T := ⟨VerShorECBranch T t, fun b => b.2.op, VerShorECBranch.faults⟩
  isFTEC F z hMin hd b := VerShorECBranch.isFTEC F z hMin hd b

/-- **Knill error correction with a Bell pair from verified cat states is fault-tolerant**
(Theorem 12.6), for logical qubits indexed by any finite type. -/
theorem verKnillBranch_isFTEC {Q lam κ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] {T : StabCode Q} {t : ℕ}
    (F : T.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : T.DistGE (2 * t + 1)) (b : VerKnillBranch T t) :
    (F.toIdealDecoder z hMin hd).IsFTEC b.2.op b.faults :=
  verKnill_isFTEC T hd F z hMin b.1.r b.1.mx b.1.mz (A := fun _ => Unit)
    (fun _ => b.2.isFault) _

/-- **Knill error correction** (Theorem 12.6) through an encoded Bell pair prepared from
verified cat states. -/
noncomputable def knillEC (t : ℕ) : ECFamily t where
  gadget T := ⟨VerKnillBranch T t, fun b => b.2.op, VerKnillBranch.faults⟩
  isFTEC F z hMin hd b := verKnillBranch_isFTEC F z hMin hd b

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {t : ℕ}

/-! ### Storage -/

/-- The product of one error for each of `m` time steps has at most as many errors as the steps
together. -/
theorem descProd_mem_siteErrors (b : ℕ → StabProtocol.ErrBranch ι) (m : ℕ) :
    descProd (fun i => (b i).E) m ∈ siteErrors (fun _ : ι => F2) (∑ i ∈ range m, (b i).s) := by
  induction m with
  | zero => exact one_mem_siteErrors 0
  | succ m ih =>
    rw [Finset.sum_range_succ, add_comm]
    exact mul_mem_siteErrors (b m).hE ih

/-- **The storage gadget for `m` time steps** (Definition 10.5, Theorem 13.3): a wait location on
every qubit of the block in every time step. A branch gives, for each step, the error of the
faulty wait locations and their number. For `m = 1` it is the storage gadget of the book. -/
def waitGadget (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    BranchGadget (Matrix (ι → F2) (ι → F2) ℂ) where
  Branch := ℕ → StabProtocol.ErrBranch ι
  op b := descProd (fun i => (b i).E) m
  faults b := ∑ i ∈ range m, (b i).s

/-- **Storage for any number of time steps is a fault-tolerant identity gate** (Definitions 10.10
and 10.11), with as many faults as faulty wait locations. -/
theorem waitGadget_isFTGate (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (m : ℕ) (b : (waitGadget ι m).Branch) :
    (F.toIdealDecoder z hMin hd).IsFTGate 1 ((waitGadget ι m).op b)
      ((waitGadget ι m).faults b) := by
  have h := F.transversal1_isFTGate z hMin hd (fun _ => SteaneFTProtocol.one_unitary)
    (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one])
    (descProd_mem_siteErrors b m)
  rwa [FT.transversal1, Matrix.piKron_one, Matrix.mul_one] at h

/-! ### Measurement -/

variable [Nonempty ι]

/-- **A Kraus branch of the sequential measurement of `Z̄_0, …, Z̄_{k-1}`** (Theorem 12.1, Lemma
13.5) with verified cat states, interleaved with the error correction of the family `𝔈`. -/
structure ECMeasBranch (𝔈 : ECFamily t) (S : StabCode ι) where
  /-- The rounds of each step. -/
  rounds : ℕ → ℕ → CSSMagicT.VerRound ι (catDeg ι)
  /-- The EC branches between the rounds of each step. -/
  ecs : ℕ → ℕ → (𝔈.gadget S).Branch

namespace ECMeasBranch

variable {𝔈 : ECFamily t}

/-- The Kraus operator of the step `m`: `2 t + 1` rounds measuring `⨂ W m`. -/
noncomputable def step (W : ℕ → ι → Matrix F2 F2 ℂ) (b : ECMeasBranch 𝔈 S) (m : ℕ) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  repProd (fun i => CliffordCat.round (W m) (toCatRound t (b.rounds m i)).γ (b.rounds m i).G
    (b.rounds m i).M (b.rounds m i).mm) (fun j => (𝔈.gadget S).op (b.ecs m j)) (2 * t)

/-- The Kraus operator of a branch: the `k` steps in sequence. -/
noncomputable def op (k : ℕ) (W : ℕ → ι → Matrix F2 F2 ℂ) (b : ECMeasBranch 𝔈 S) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  QCode.IdealDecoder.seqProd (b.step W) k

/-- The outcome of a branch: the majority of the rounds of each step, flipped by `f`. -/
noncomputable def outcome (f : Fin k → F2) (b : ECMeasBranch 𝔈 S) : Fin k → F2 :=
  fun j => majority (2 * t + 1) (fun i => (toCatRound t (b.rounds j.val i)).bit) + f j

/-- The faults of the step `m`: those of its rounds and of its error corrections. -/
noncomputable def stepFaults (b : ECMeasBranch 𝔈 S) (m : ℕ) : ℕ :=
  ∑ i ∈ range (2 * t + 1), (toCatRound t (b.rounds m i)).faults +
    ∑ j ∈ range (2 * t), (𝔈.gadget S).faults (b.ecs m j)

/-- The faults of a branch. -/
noncomputable def faults (k : ℕ) (b : ECMeasBranch 𝔈 S) : ℕ := ∑ m ∈ range k, b.stepFaults m

variable (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
  (hd : S.DistGE (2 * t + 1))

/-- **Each step of the sequential measurement acts on corrupted encoders** as the ideal
measurement of `Z̄_{m mod k}` onto the majority of its rounds flipped by the sign, with the output
error bounded by the input weight plus the faults of the step. -/
theorem step_mul_enc [NeZero k] {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (b : ECMeasBranch 𝔈 S) (m r : ℕ) (hr : r + b.stepFaults m ≤ t)
    (E : Matrix (ι → F2) (ι → F2) ℂ) (hE : E ∈ siteErrors (fun _ : ι => F2) r) :
    ∃ G ∈ siteErrors (fun _ : ι => F2) (r + b.stepFaults m),
      b.step (zWs F) m * E * (F.toIdealDecoder z hMin hd).enc.toMatrix =
        G * (F.toIdealDecoder z hMin hd).enc.toMatrix *
          logProj (Pauli.toMatrix (Pauli.Z (qIdx k m) : Pauli (Fin k)))
            (majority (2 * t + 1) (fun i => (toCatRound t (b.rounds m i)).bit) +
              f (qIdx k m)) := by
  have hU := F.piKron_isLogicalInvolution z hMin hd (W := zWj F (qIdx k m))
    (fun _ => siteHerm_mul_self _ _)
    (piKron_mul_encoderMatrix F.toLogicalFrame z (qIdx k m) (hf (qIdx k m)))
  obtain ⟨G, hG, hY⟩ := hU.repProd_mul_enc_le
    (sA := fun i => (toCatRound t (b.rounds m i)).faults)
    (sB := fun j => (𝔈.gadget S).faults (b.ecs m j))
    (oA := fun i => (toCatRound t (b.rounds m i)).bit)
    (fun i _ => CliffordCat.round_isCliffRound (fun _ => siteHerm_mul_self _ _)
      (b.rounds m i).mm (toCatRound t (b.rounds m i)).hγ (b.rounds m i).hG (b.rounds m i).hM)
    (fun j _ => 𝔈.isFTEC F z hMin hd (b.ecs m j)) hr hE
  refine ⟨G, hG, ?_⟩
  rw [← logProj_sgn_smul]
  exact hY

/-- **The measurement of all the logical `Z̄_j` in sequence with verified cat states is
fault-tolerant** (Theorem 12.1, Lemma 13.5, Definition 10.15), whatever the fault-tolerant error
correction between the rounds. -/
theorem isFTMeas [NeZero k] {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (b : ECMeasBranch 𝔈 S) :
    (F.toIdealDecoder z hMin hd).IsFTMeas (Matrix.single (b.outcome f) (b.outcome f) 1)
      (b.op k (zWs F)) (b.faults k) := by
  have h := (F.toIdealDecoder z hMin hd).seqProd_isFTMeas (M := b.step (zWs F))
    (P := fun m => logProj (Pauli.toMatrix (Pauli.Z (qIdx k m) : Pauli (Fin k)))
      (majority (2 * t + 1) (fun i => (toCatRound t (b.rounds m i)).bit) + f (qIdx k m)))
    (s := b.stepFaults) (n := k)
    (fun m _ r hr E hE => b.step_mul_enc F z hMin hd hf m r hr E hE)
    (by rw [seqProd_logProj_eq_single, Matrix.single_mul_single_same, mul_one])
  have hout : (fun i : Fin k => majority (2 * t + 1)
      (fun j => (toCatRound t (b.rounds i.val j)).bit) + f (qIdx k i.val)) = b.outcome f := by
    funext i
    rw [qIdx_val]
    rfl
  rwa [seqProd_logProj_eq_single, hout] at h

end ECMeasBranch

end StabProtocol.Multi.Magic133.Det
