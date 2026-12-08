/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamScanFault

/-!
# Fixed branches of a circuit-faulty repeated ZZ merge and split

Each slice performs the four parallel seam CNOT layers and then every old Z
row in the established serial order. Only the opening seam prepares bridges.
The last operation destructively reads the live bridges in X and applies the
physical frame selected by the reported word. No extra ideal syndrome is read.
-/

open Matrix Finset
open Toric.Extraction (bitSign)
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.CircuitNoise

variable {m : ℕ}

structure Slice (m : ℕ) where
  seam : SeamShot m
  bulk : (j : OldZ m) → List (RowFault j)
  record : Time.Rec m

def Slice.word (x : Slice m) : Rows m := x.record ∘ Sum.inr

noncomputable def Slice.inherited (x : Slice m) : List (Event m) :=
  (univ.toList : List (OldZ m)).map (fun j => .inherited j (x.bulk j) (x.record (.inl j)))

noncomputable def tailEvents (first : Slice m) (rest : List (Slice m)) :=
  first.inherited ++ rest.flatMap (fun x => Event.seam x.seam x.word :: x.inherited)

noncomputable def execute {α : Type} (es : List (Event m)) (A : Matrix (DataBits m) α ℂ) :=
  es.foldl (fun B e => e.operator * B) A

noncomputable def propagate (es : List (Event m)) (s : Rows m) (F : Frame m) :=
  es.foldl (fun G e => e.advance s G) F

theorem execute_eq (es : List (Event m)) (s : Rows m) (F : Frame m)
    (A : Matrix (DataBits m) (Early.Word m) ℂ) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) (start : A *ᵥ ψ = F.act s ψ) :
    execute es A *ᵥ ψ = (propagate es s F).act s ψ := by
  induction es generalizing F A with
  | nil => exact start
  | cons e es ih =>
    apply ih
    rw [← Matrix.mulVec_mulVec,start,advance_eq _ _ _ enc]

/-- The latent initial seam record for this fixed history and raw tape. -/
def Slice.seed (x : Slice m) := x.seam.clean x.word

noncomputable def beforeSplit (first : Slice m) (rest : List (Slice m)) :=
  execute (tailEvents first rest) (seamRun first.seam first.word (prepK m))

noncomputable def beforeFrame (first : Slice m) (rest : List (Slice m)) :=
  propagate (tailEvents first rest) first.seed
    ⟨first.seam.insertions.outputPauli,first.seam.sign first.word⟩

theorem beforeSplit_eq (first : Slice m) (rest : List (Slice m)) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    beforeSplit first rest *ᵥ ψ = (beforeFrame first rest).act first.seed ψ := by
  apply execute_eq _ _ _ _ enc
  rw [opening,Matrix.smul_mulVec,← Matrix.mulVec_mulVec]
  rfl

/-- Single-site faults immediately before the X bras (patch waits are at
the same layer), classical bridge-report flips, after-frame gate/wait
Paulis, and separately charged final patch idles. -/
structure SplitFaults (m : ℕ) where
  atRead : List (Data m × Pauli Unit)
  flipped : List (Fin m)
  afterFrame : List (Patches m × Pauli Unit)
  terminal : List (Patches m × Pauli Unit)

def sites {V : Type} [Fintype V] [DecidableEq V] (xs : List (V × Pauli Unit)) : Pauli V :=
  (xs.map (fun z => Bulk.site z.1 z.2)).reverse.prod

def SplitFaults.braWord (h : SplitFaults m) (t : Fin m → F2) :=
  t + (h.flipped.map (fun i => Pi.single i (1 : F2))).sum

def SplitFaults.data (h : SplitFaults m) (F : Frame m) := sites h.atRead * F.data

def SplitFaults.idealWord (h : SplitFaults m) (t : Fin m → F2) (F : Frame m) :=
  h.braWord t + (h.data F).z ∘ Sum.inr

def SplitFaults.output (h : SplitFaults m) (t : Fin m → F2) (F : Frame m) :=
  sites h.terminal * sites h.afterFrame * Split.frame t *
    patchPauli (h.data F) * Split.frame (h.idealWord t F)

noncomputable def SplitFaults.coeff (h : SplitFaults m) (s : Rows m) (t : Fin m → F2)
    (F : Frame m) := F.factor * bitSign (h.braWord t ⬝ᵥ ((h.data F).x ∘ Sum.inr)) *
      Split.scalar s (h.idealWord t F)

noncomputable def splitOperator (h : SplitFaults m) (t : Fin m → F2) :=
  Pauli.toMatrix (sites h.terminal) * (Pauli.toMatrix (sites h.afterFrame) *
    (Pauli.toMatrix (Split.frame t) * (bridgeRead (h.braWord t) * Pauli.toMatrix (sites h.atRead))))

private theorem split_matrix (h : SplitFaults m) (s : Rows m) (t : Fin m → F2) (F : Frame m) :
    splitOperator h t * (Pauli.toMatrix F.data * ideal s) =
      (bitSign (h.braWord t ⬝ᵥ ((h.data F).x ∘ Sum.inr)) * Split.scalar s (h.idealWord t F)) •
        (Pauli.toMatrix (h.output t F) * Split.parityProj m (Time.bit s)) := by
  have clean (r : Fin m → F2) : bridgeRead r * ideal s = Split.scalar s r •
      (Pauli.toMatrix (Split.frame r) * Split.parityProj m (Time.bit s)) := by
    have hr : Split.word ((Split.wordEquiv m).symm r) = r := (Split.wordEquiv m).apply_symm_apply r
    simpa only [ideal_record,hr,Time.bit,bridgeRead,ideal] using
      Split.raw_branch ((recordEquiv m).symm s) ((Split.wordEquiv m).symm r)
  simp only [splitOperator,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Pauli.toMatrix (sites h.atRead)),← map_mul,
    ← Matrix.mul_assoc (bridgeRead _),bridgeRead_pauli,Matrix.smul_mul,Matrix.mul_assoc,clean]
  simp only [SplitFaults.output,SplitFaults.data,SplitFaults.idealWord,map_mul,Matrix.mul_assoc,
    Matrix.mul_smul,smul_smul]

noncomputable def finished (first : Slice m) (rest : List (Slice m)) (h : SplitFaults m)
    (t : Fin m → F2) := splitOperator h t * beforeSplit first rest

/-- Every fixed branch on an arbitrary encoded input, with its full
complex coefficient (zero for rejected intermediate records). The logical
projector acts on the incoming state. The residual output Pauli depends
on the true faults, including any misreported bridge sign. -/
theorem finished_eq (first : Slice m) (rest : List (Slice m)) (h : SplitFaults m)
    (t : Fin m → F2) {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    let F := beforeFrame first rest
    finished first rest h t *ᵥ ψ = h.coeff first.seed t F •
      (Pauli.toMatrix (h.output t F) *ᵥ (Split.parityProj m (Time.bit first.seed) *ᵥ ψ)) := by
  dsimp only
  rw [finished,← Matrix.mulVec_mulVec,beforeSplit_eq _ _ enc,Frame.act,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec _ (Pauli.toMatrix _),Matrix.mulVec_mulVec,split_matrix,Matrix.smul_mulVec,
    smul_smul,Matrix.mulVec_mulVec]
  congr 1
  exact (mul_assoc ..).symm

/-- Changing only split faults or the reported bridge word cannot change
which incoming branches are nonzero. All intermediate record conditions
are stored in the pre-split factor. -/
theorem finished_nonzero (first : Slice m) (rest : List (Slice m)) (h : SplitFaults m)
    (t : Fin m → F2) {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    finished first rest h t *ᵥ ψ ≠ 0 ↔ (beforeFrame first rest).factor ≠ 0 ∧
      Split.parityProj m (Time.bit first.seed) *ᵥ ψ ≠ 0 := by
  have faithful (P : Pauli (Patches m)) (v : Early.Word m → ℂ) :
      Pauli.toMatrix P *ᵥ v = 0 ↔ v = 0 := by
    constructor
    · intro zero
      have eq := congrArg (fun w => Pauli.toMatrix P⁻¹ *ᵥ w) zero
      simpa only [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec,
        Matrix.mulVec_zero] using eq
    · rintro rfl
      exact Matrix.mulVec_zero _
  rw [finished_eq _ _ _ _ enc]
  simp [SplitFaults.coeff,Split.scalar,Split.globalSign,bitSign,-Matrix.mulVec_mulVec,faithful]

theorem finished_reference {R : Type} (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) (first : Slice m) (rest : List (Slice m))
    (h : SplitFaults m) (t : Fin m → F2) :
    let F := beforeFrame first rest
    finished first rest h t * Ψ = h.coeff first.seed t F •
      (Pauli.toMatrix (h.output t F) * (Split.parityProj m (Time.bit first.seed) * Ψ)) := by
  dsimp only
  ext x j
  have eq := congrFun (finished_eq first rest h t (enc j)) x
  rw [← Matrix.mul_assoc]
  rw [Matrix.mulVec_mulVec] at eq
  exact eq

end LatticeSurgery.Seam.CircuitNoise
