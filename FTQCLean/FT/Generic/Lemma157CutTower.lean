/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157CutDecoder
import FTQCLean.FT.Generic.Lemma157FragileTower

/-!
# Lemma 15.7 for a concatenation, from an arbitrary initial state

Gottesman, Section 15.8.3, Lemma 15.7, eq. (15.94). The simulation `Kit.levSeq` of a circuit by `L`
levels of gadget tables is run from an arbitrary state of the physical systems, such as `|0…0⟩`, and
a logical operator `U` acts on the physical systems between two locations. If the first locations
of the circuit on its systems, from the beginning and from the cut on, have shapes whose gadgets
idle at every level, one decoder maps the fault runs of this computation to the fault runs of the
circuit with `U`, from an arbitrary initial state, on the bad locations and the first locations of
the circuit.

## Main definitions

* `Kit.cutSeq`: the cut of the simulation.
* `Kit.logSeq`: the operator on the physical systems of a logical operator.

## Main statements

* `Kit.logSeq_isometry`: a unitary logical operator is unitary on the physical systems.
* `Kit.exists_seqDec_cut`: **one decoder for all fault paths, all logical operators and all initial
  states.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Theorem 15.5, Lemma 15.7, eq. (15.94); Section 13.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile QHam

namespace Kit

section OneLevel

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W]
  [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)

theorem logOp_add {B : Type} [Fintype B] [DecidableEq B] (U U' : Matrix (B → Lb') (B → Lb') ℂ) :
    K.logOp (U + U') = K.logOp U + K.logOp U' := by
  unfold logOp
  rw [add_kronecker, Matrix.mul_add, Matrix.add_mul]

theorem logOp_smul {B : Type} [Fintype B] [DecidableEq B] (c : ℂ)
    (U : Matrix (B → Lb') (B → Lb') ℂ) : K.logOp (c • U) = c • K.logOp U := by
  unfold logOp
  rw [smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]

theorem logOp_one {B : Type} [Fintype B] [DecidableEq B] :
    K.logOp (1 : Matrix (B → Lb') (B → Lb') ℂ) = 1 := by
  unfold logOp
  rw [one_kronecker_one, Matrix.mul_one]
  exact gd_isometry (B := B) K.code

/-- **A unitary logical operator is unitary on the systems of the blocks.** -/
theorem logOp_isometry {B : Type} [Fintype B] [DecidableEq B] {U : Matrix (B → Lb') (B → Lb') ℂ}
    (hU : Uᴴ * U = 1) : (K.logOp U)ᴴ * K.logOp U = 1 := by
  have h1 := gd_unitary (B := B) K.code
  have h2 := gd_isometry (B := B) K.code
  unfold logOp
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (gd K.code _)ᴴ _, h1, Matrix.one_mul, ← Matrix.mul_assoc (Uᴴ ⊗ₖ _),
    ← mul_kronecker_mul, hU, Matrix.one_mul, one_kronecker_one, Matrix.one_mul, h2]

theorem cutPos_le {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)
    (k : ℕ) : K.cutPos C k ≤ K.nc C + 2 := by
  have h := congrArg List.length (K.map_locE_eq C k)
  rw [List.length_map, List.length_finRange, List.length_append] at h
  exact (Nat.le_add_right _ _).trans h.symm.le

end OneLevel

section Seq

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type}
  (K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m))

/-- **The cut of the simulation** by `L` levels, for the cut before the location `k`. -/
noncomputable def cutSeq : ∀ L (_ : KSpec (A L) Out), ℕ → ℕ
  | 0, _, k => k
  | L + 1, s, k => cutSeq L ((K L).ftSpec s) ((K L).cutPos s.circ k)

/-- **The operator on the physical systems of a logical operator** of the circuit. -/
noncomputable def logSeq : ∀ L (s : KSpec (A L) Out), Matrix (s.B → Lb L) (s.B → Lb L) ℂ →
    Matrix ((levSeq K L s).B → Lb 0) ((levSeq K L s).B → Lb 0) ℂ
  | 0, _, U => U
  | L + 1, s, U => logSeq L ((K L).ftSpec s) ((K L).logOp U)

theorem logSeq_isometry : ∀ L (s : KSpec (A L) Out) {U : Matrix (s.B → Lb L) (s.B → Lb L) ℂ},
    Uᴴ * U = 1 → (logSeq K L s U)ᴴ * logSeq K L s U = 1
  | 0, _, _, h => h
  | L + 1, s, _, h => logSeq_isometry L ((K L).ftSpec s) ((K L).logOp_isometry h)

theorem logSeq_add : ∀ L (s : KSpec (A L) Out) (U U' : Matrix (s.B → Lb L) (s.B → Lb L) ℂ),
    logSeq K L s (U + U') = logSeq K L s U + logSeq K L s U'
  | 0, _, _, _ => rfl
  | L + 1, s, U, U' => (congrArg (logSeq K L ((K L).ftSpec s)) ((K L).logOp_add U U')).trans
      (logSeq_add L ((K L).ftSpec s) _ _)

theorem logSeq_smul : ∀ L (s : KSpec (A L) Out) (c : ℂ) (U : Matrix (s.B → Lb L) (s.B → Lb L) ℂ),
    logSeq K L s (c • U) = c • logSeq K L s U
  | 0, _, _, _ => rfl
  | L + 1, s, c, U => (congrArg (logSeq K L ((K L).ftSpec s)) ((K L).logOp_smul c U)).trans
      (logSeq_smul L ((K L).ftSpec s) c _)

theorem logSeq_one : ∀ L (s : KSpec (A L) Out), logSeq K L s 1 = 1
  | 0, _ => rfl
  | L + 1, s => (congrArg (logSeq K L ((K L).ftSpec s)) (K L).logOp_one).trans
      (logSeq_one L ((K L).ftSpec s))

theorem cutSeq_le : ∀ L (s : KSpec (A L) Out) {k : ℕ}, k ≤ s.n + 2 →
    cutSeq K L s k ≤ (levSeq K L s).n + 2
  | 0, _, _, h => h
  | L + 1, s, k, _ => cutSeq_le L ((K L).ftSpec s) ((K L).cutPos_le s.circ k)

variable {K} {fr : ∀ m, (A m).Sh → Bool} {t : ℕ}

/-- **One decoder of the simulation for all fault paths, all logical operators between two locations
and all initial states** (Gottesman, Lemma 15.7 and eq. (15.94), with Section 13.5). The shapes `Q`
idle at every level, and the first location on every system, from the beginning and from the
location `k` on, has a shape in `Q`. -/
theorem exists_seqDec_cut [∀ m, Inhabited (Lb m)] (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hsz : ∀ m σ, fr (m + 1) σ = true → t + 1 ≤ (K m).ng σ + 2) {Q : ∀ m, (A m).Sh → Prop}
    (hQ : ∀ m σ, Q (m + 1) σ → (K m).Idle (Q m) σ) :
    ∀ L (s : KSpec (A L) Out), ∃ (J : Type) (_ : Fintype J)
      (Dec : ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb L)) × J → ℂ)),
      ∀ (U : Matrix (s.B → Lb L) (s.B → Lb L) ℂ) (k : ℕ), k ≤ s.n + 2 →
        s.circ.FirstIn (Q L) 0 → s.circ.FirstIn (Q L) k →
          IsSpanDecoder ((levSeq K L s).circ.cutSpan (logSeq K L s U) (cutSeq K L s k))
            (s.circ.cutSpan U k) (badSeqF K fr t L s) (levSeq K L s).circ.readR s.circ.readR J Dec
  | 0, _ => ⟨Unit, inferInstance, idDec _, fun _ _ _ _ _ => IsSpanDecoder.refl _ _⟩
  | L + 1, s => by
    obtain ⟨J, hJ, Dec, hDec⟩ := exists_seqDec_cut hK hsz hQ L ((K L).ftSpec s)
    refine ⟨(((K L).compile s.circ).Rec × (s.B → Rb L)) × J, inferInstance,
      compDec Dec ((K L).runDec s.circ), fun U k hk h0 hk' => ?_⟩
    have h0' : s.circ.FirstIn ((K L).Idle (Q L)) 0 := fun b =>
      (h0 b).imp fun _ h => ⟨h.1, hQ L _ h.2⟩
    have hk'' : s.circ.FirstIn ((K L).Idle (Q L)) k := fun b =>
      (hk' b).imp fun _ h => ⟨h.1, hQ L _ h.2⟩
    have h1 := firstIn_compile h0'
    rw [cutPos, List.take_zero, List.flatMap_nil, List.length_nil] at h1
    exact (hDec _ _ ((K L).cutPos_le s.circ k) h1 (firstIn_compile hk'')).comp
      (isSpanDecoder_runDec_cut (hK L) (hsz L) hk h0' hk'' U)

end Seq

end Kit

end HilbertMB
