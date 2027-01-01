/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Echo
import FTQCLean.FT.Noise.Models.SharedBath
import FTQCLean.FT.Gadget.PermutationCat.Kraus

/-!
# Taking product rotations out of a noisy transport sequence

A product frame can be large and site dependent. Conjugating a whole
layer by it preserves the local supports, ordering, bath and individual
norm allowances. The argument concerns the actual noisy circuit and
does not assume perfect control pulses.
-/

open Finset Matrix AmplitudeMasks PersistentEnv
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace AtomArray.Transport.Echo

noncomputable section

variable {A E L : Type}

/-- A choice of single-qubit unitaries. -/
structure Frame (A : Type) where
  site : A → Matrix F2 F2 ℂ
  unitary : ∀ i, (site i)ᴴ * site i = 1

namespace Frame

def identity (A : Type) : Frame A := ⟨fun _ => 1, fun _ => by simp⟩

def rotations (θ : A → ℝ) : Frame A :=
  ⟨fun i => turn (θ i), fun i => by rw [turn_star, ← turn_add, neg_add_cancel, turn_zero]⟩

def invert (A : Type) : Frame A :=
  ⟨fun _ => Universality.pauliX, fun _ => by rw [bit_star, bit_sq]⟩

def compose (B C : Frame A) : Frame A where
  site i := B.site i * C.site i
  unitary i := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B.site i)ᴴ,
      B.unitary, Matrix.one_mul, C.unitary]

variable [Fintype A] [DecidableEq A] (B : Frame A)

def matrix := piKron B.site

omit [DecidableEq A] in
theorem matrix_identity : (identity A).matrix = 1 := piKron_one

omit [DecidableEq A] in
theorem matrix_rotations (θ : A → ℝ) : (rotations θ).matrix = rotation θ := rfl

theorem matrix_invert : (invert A).matrix = zeroOp (flips univ.toList) := pi_flip.symm

theorem matrix_compose (C : Frame A) : (B.compose C).matrix = B.matrix * C.matrix :=
  (piKron_mul _ _).symm

theorem gram : B.matrixᴴ * B.matrix = 1 := by
  simp only [matrix, piKron_conjTranspose, piKron_mul, B.unitary, piKron_one]

variable [Fintype E] [DecidableEq E]

def joint (E : Type) [DecidableEq E] : Joint A E := B.matrix ⊗ₖ 1

omit [Fintype E] [DecidableEq A] in
theorem joint_identity : (identity A).joint E = 1 := by
  rw [joint, matrix_identity, one_kronecker_one]

theorem joint_gram : (B.joint E)ᴴ * B.joint E = 1 := by
  rw [joint, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, B.gram,
    Matrix.one_mul, one_kronecker_one]

theorem joint_gram' : B.joint E * (B.joint E)ᴴ = 1 :=
  mul_eq_one_comm.mp B.joint_gram

def adapt (U : Joint A E) := (B.joint E)ᴴ * U * B.joint E

theorem adapt_one : B.adapt (1 : Joint A E) = 1 := by
  rw [adapt, Matrix.mul_one, B.joint_gram]

theorem adapt_mul (U V : Joint A E) : B.adapt (U * V) = B.adapt U * B.adapt V := by
  simp only [adapt, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (B.joint E) (B.joint E)ᴴ, B.joint_gram', Matrix.one_mul]

theorem adapt_free (U : Matrix E E ℂ) :
    B.adapt ((1 : Matrix (A → F2) (A → F2) ℂ) ⊗ₖ U) = 1 ⊗ₖ U := by
  rw [adapt, joint, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, B.gram]

theorem adapt_gram {U : Joint A E} (hu : Uᴴ * U = 1) : (B.adapt U)ᴴ * B.adapt U = 1 := by
  have hh : (B.adapt U)ᴴ = B.adapt Uᴴ := by
    simp only [adapt, Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hh, ← B.adapt_mul, hu, B.adapt_one]

theorem adapt_small (U : Joint A E) (V : Matrix E E ℂ) :
    ‖B.adapt U - 1 ⊗ₖ V‖ ≤ ‖U - 1 ⊗ₖ V‖ := by
  have h : B.adapt U - 1 ⊗ₖ V = B.adapt (U - 1 ⊗ₖ V) := by
    conv => lhs; rhs; rw [← B.adapt_free V]
    rw [adapt, adapt, adapt, Matrix.mul_sub, Matrix.sub_mul]
  have h₁ : ‖B.joint E‖ ≤ 1 := (Grouped.gram_iff _).mp B.joint_gram.le
  have h₂ : ‖(B.joint E)ᴴ‖ ≤ 1 :=
    (Grouped.gram_iff _).mp (by rw [conjTranspose_conjTranspose, B.joint_gram'])
  rw [h, adapt]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h₁).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h₂)

theorem adapt_support {S : Finset A} {U : Joint A E} (hu : U ∈ interactionsOn S) :
    B.adapt U ∈ interactionsOn S := by
  induction hu using Submodule.span_induction with
  | mem M h =>
    obtain ⟨N,V,hN,rfl⟩ := h
    rw [adapt, joint, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    refine Submodule.subset_span ⟨_, V, ?_, rfl⟩
    rw [matrix, piKron_conjTranspose]
    exact hN.piKron_mul_mul_piKron B.unitary
  | zero => simp [adapt]
  | add U V _ _ hu hv =>
    rw [adapt, Matrix.mul_add, Matrix.add_mul]
    exact Submodule.add_mem _ hu hv
  | smul c U _ hu =>
    rw [adapt, Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ _ hu

variable {S : L → Finset A} {w : L → ℝ} (P : Couplings S E w)

/-- Move an arbitrary strength bound through a product frame. -/
def transform : Couplings S E w where
  order := P.order
  once := P.once
  all := P.all
  U l := B.adapt (P.U l)
  neutral := P.neutral
  support l := B.adapt_support (P.support l)
  unitary l := B.adapt_gram (P.unitary l)
  contract := P.contract
  small l := (B.adapt_small _ _).trans (P.small l)

theorem actual :
    (B.transform P).eval (fun _ => .actual) = B.adapt (P.eval fun _ => .actual) := by
  change (P.order.map fun i => B.adapt (P.U i)).prod = B.adapt (P.order.map P.U).prod
  induction P.order with
  | nil => exact B.adapt_one.symm
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      B.adapt_mul, ih]

theorem cancel : B.joint E * (B.transform P).eval (fun _ => .actual) =
    P.eval (fun _ => .actual) * B.joint E := by
  rw [B.actual, adapt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.joint_gram', Matrix.one_mul]

end Frame

open PermutationCat.Quantum (evolve evolve_succ)

variable [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

/-- One physical pulse, possibly preceded by motion. The single-qubit
frame is recorded immediately after this pulse. -/
structure Beat (A : Type) where
  ideal : FlatCircuit A
  pulse : FlatCircuit A
  phase : Field A → A → ℝ
  after : Field A → Frame A

namespace Beat

variable (f : Field A)

def applied (g : Beat A) := zeroOp g.pulse * rotation (g.phase f)

/-- Local equality between the physical and the decoded frames. -/
def Relates (B : Frame A) (g : Beat A) : Prop :=
  g.applied f * B.matrix = (g.after f).matrix * zeroOp g.ideal

theorem step {B : Frame A} {g : Beat A} (h : g.Relates f B) (U : Joint A E) :
    U * (g.applied f ⊗ₖ 1) * B.joint E =
      (g.after f).joint E * ((g.after f).adapt U * (zeroOp g.ideal ⊗ₖ 1)) := by
  have he : (g.applied f ⊗ₖ (1 : Matrix E E ℂ)) * B.joint E =
      (g.after f).joint E * (zeroOp g.ideal ⊗ₖ 1) := by
    rw [Frame.joint, Frame.joint, ← mul_kronecker_mul, ← mul_kronecker_mul, h]
  rw [Matrix.mul_assoc, he, Frame.adapt, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Frame.joint_gram', Matrix.one_mul]

/-- Adjacent frame equalities must meet at every intermediate pulse. -/
inductive Chain : Frame A → List (Beat A) → Frame A → Prop where
  | nil (B : Frame A) : Chain B [] B
  | cons {B C : Frame A} {g : Beat A} {l : List (Beat A)} :
      g.Relates f B → Chain (g.after f) l C → Chain B (g :: l) C

variable {f} {B C D : Frame A} {l l' : List (Beat A)} {n : ℕ}

theorem Chain.append (h : Chain f B l C) (h' : Chain f C l' D) :
    Chain f B (l ++ l') D := by
  induction h with
  | nil => exact h'
  | cons hg _ ih => exact .cons hg (ih h')

theorem Chain.execute (g : Fin n → Beat A) (h : Chain f B (List.ofFn g) C)
    (U : Fin n → Joint A E) :
    evolve (fun i => U i * ((g i).applied f ⊗ₖ 1)) * B.joint E =
      C.joint E * evolve (fun i => ((g i).after f).adapt (U i) * (zeroOp (g i).ideal ⊗ₖ 1)) := by
  induction n generalizing B with
  | zero =>
    rw [List.ofFn_zero] at h
    cases h
    simp [evolve]
  | succ n ih =>
    rw [List.ofFn_succ] at h
    cases h with
    | cons h₁ h₂ =>
      rw [evolve_succ, evolve_succ, Matrix.mul_assoc, step _ h₁, ← Matrix.mul_assoc,
        ih (fun i => g i.succ) h₂ (fun i => U i.succ), Matrix.mul_assoc]

/-- The accumulated twists disappear at both ends of a closed sequence.
Every physical interaction can use the same quantum environment. -/
theorem execute (g : Fin n → Beat A)
    (h : Chain f (Frame.identity A) (List.ofFn g) (Frame.identity A))
    {S : Fin n → L → Finset A} {w : Fin n → L → ℝ}
    (P : ∀ i, Couplings (S i) E (w i)) :
    evolve (fun i => (P i).eval (fun _ => .actual) * ((g i).applied f ⊗ₖ 1)) =
      evolve (fun i => (((g i).after f).transform (P i)).eval (fun _ => .actual) *
        (zeroOp (g i).ideal ⊗ₖ 1)) := by
  simp only [Frame.actual]
  simpa only [Frame.joint_identity, Matrix.mul_one, Matrix.one_mul] using
    h.execute g (fun i => (P i).eval (fun _ => .actual))

end Beat

namespace Beat

/-- A direct Raman operation at the home layout. -/
def home (m : FlatCircuit A) : Beat A := ⟨m,m,fun _ => 0,fun _ => Frame.identity A⟩

theorem home_chain (m : FlatCircuit A) (f : Field A) :
    Chain f (Frame.identity A) [home m] (Frame.identity A) := by
  refine .cons ?_ (.nil _)
  simp only [Relates, applied, home, rotation_zero, Frame.matrix_identity,
    Matrix.mul_one, Matrix.one_mul]

variable {params : Params} {u : ℕ} {F : ℕ → ℕ} {W : Finset Point}
  {p : A → Point} {m : FlatCircuit A} (v : Visit params u F W p m)

/-- During a measurement the middle operation can be treated as a
separate projector. Pass the empty circuit for `g` in that case. -/
def excursion (g : FlatCircuit A) : List (Beat A) :=
  [⟨g,g,(fun f => f.phase v.trip.out), fun f => Frame.rotations (f.phase v.trip.out)⟩,
   ⟨[],flips univ.toList,(fun _ => 0),
     fun f => (Frame.invert A).compose (Frame.rotations (f.phase v.trip.out))⟩,
   ⟨[],flips univ.toList,(fun f => f.phase v.trip.back), fun _ => Frame.identity A⟩]

theorem excursion_chain (f : Field A) (g : FlatCircuit A)
    (h : Commute (zeroOp g) (rotation (f.phase v.trip.out))) :
    Chain f (Frame.identity A) (excursion v g) (Frame.identity A) := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.nil _)))
  · simp only [Relates, applied, Frame.matrix_rotations, Frame.matrix_identity, Matrix.mul_one]
    exact h
  · simp only [Relates, applied, Frame.matrix_rotations, Frame.matrix_invert,
      Frame.matrix_compose, rotation_zero, zeroOp_nil, Matrix.mul_one]
  · simp only [Relates, applied, Frame.matrix_rotations, Frame.matrix_invert, Frame.matrix_identity,
      Frame.matrix_compose, zeroOp_nil, Matrix.mul_one]
    rw [← f.paired v.trip.paired, ← Matrix.mul_assoc, reverse_phase, ← rotation_add,
      neg_add_cancel, rotation_zero]

end Beat

end

end AtomArray.Transport.Echo
