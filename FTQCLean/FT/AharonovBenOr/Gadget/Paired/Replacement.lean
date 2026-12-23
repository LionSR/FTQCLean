/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FlaggedCoupling
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.ProbeCopy

/-!
# Physical replacement controlled by the paired probes

A private indication dit controls precisely one addressed swap between
the first and fifth blocks. The entire ideal stage retains the probes,
all workspace, both output blocks, and an arbitrary reference.
-/

open Matrix QuantumCircuit ManyBody
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PairedReplacement

open FlaggedCoupling (Port Grid System CellMatrix geometry mem_cell cellBasis pack)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

private def otherPort : Port → Port
  | .data => .target
  | .target => .data
  | .reject => .reject

/-- Native three-qudit permutation. The flag label one swaps the first
and spare dits. All other flag labels give the identity. -/
def localSwap : Equiv.Perm (Port → ZMod p) :=
  Function.Involutive.toPerm
    (fun x s => if x .reject = 1 then x (otherPort s) else x s)
    (fun x => by
      funext s
      cases s <;> by_cases h : x .reject = 1 <;> simp [otherPort, h])

def gridSwap : Equiv.Perm (Grid I p) :=
  Function.Involutive.toPerm
    (fun x s => localSwap p (fun b => x (s.1, b)) s.2)
    (fun x => funext fun ⟨i, b⟩ => congrFun ((localSwap p).symm_apply_apply
      (fun s => x (i, s))) b)

def cellSwap (i : I) : Equiv.Perm (Config (fun _ : (geometry I).cell i => ZMod p)) :=
  (cellBasis p i).trans ((localSwap p).trans (cellBasis p i).symm)

noncomputable def swapCellMatrix (i : I) : CellMatrix p i := Qudit.permMatrix (cellSwap p i)

private theorem swapCells_unitary :
    (FlaggedCoupling.layer p (swapCellMatrix (I := I) p)).Forall
      KrausGate.ev KrausFamily.IsUnitary := by
  apply Layer.forall_ofCells KrausGate.ev (KrausFamily.isUnitary_single (one_mem _))
  intro b
  exact KrausFamily.isUnitary_single (Qudit.permMatrix_mem_unitaryGroup _)

/-- One layer of addressed three-dit controlled swaps. The declared
cells use the actual first, fifth and private indication ports. -/
noncomputable def swapCircuit (I : Type) [Fintype I] [DecidableEq I] :
    UnitaryCircuit (geometry I) (System I p) :=
  UnitaryCircuit.ofLayer (FlaggedCoupling.layer p (swapCellMatrix p)) (swapCells_unitary p)

private theorem evalSwap_eq :
    FlaggedCoupling.evalLayer p (swapCellMatrix p) = (swapCircuit p I).op :=
  (UnitaryCircuit.op_ofLayer _ _ (fun _ => (), fun _ => ())).symm

omit [Fintype I] in
private theorem cellSwap_restrict (x : Grid I p) (i : I) :
    cellSwap p i (fun s => x s.val) = fun s => gridSwap p x s.val := by
  funext ⟨⟨j, s⟩, h⟩
  have hj : j = i := (mem_cell i (j, s)).mp h
  subst j
  rfl

theorem swapCircuit_eq : (swapCircuit p I).op = Qudit.permMatrix (gridSwap p) := by
  ext y x
  rw [← evalSwap_eq, Qudit.permMatrix_apply]
  exact FlaggedCoupling.evalLayer_perm_entry p (cellSwap p) (gridSwap p)
    (cellSwap_restrict p) y x

/-- An arbitrary replacement of a single physical controlled-swap cell
is exactly an output operator on that cell, even with coherent flags. -/
theorem swap_fault (i : I) (A : CellMatrix p i) :
    ∃ E ∈ ManyBody.supportedOperators (System I p) ((geometry I).cell i),
      FlaggedCoupling.evalLayer p (FlaggedCoupling.replaceAt p (swapCellMatrix p) i A) =
        E * (swapCircuit p I).op := by
  rw [← evalSwap_eq]
  exact FlaggedCoupling.evalLayer_replace_one_cell p (swapCellMatrix p) i
    (Qudit.permMatrix_mem_unitaryGroup _) A

abbrev SpareBank (I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  I → {s : LaneSite I p // s ≠ PrivateRejectionFlags.flagSite p} → ZMod p
abbrev Spectator (R I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  (R × Probe I p) × SpareBank I p

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (Live R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (SpareBank I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance
local instance : DecidableEq (Spectator R I p) := inferInstance

/-- Move the designated physical flag out of each private workspace. -/
def splitFlags : Bank I p ≃ SpareBank I p × Word I p where
  toFun z := (fun j s => z j s.val, flags p z)
  invFun a j s := if h : s = PrivateRejectionFlags.flagSite p then a.2 j else a.1 j ⟨s, h⟩
  left_inv z := by
    funext j s
    by_cases h : s = PrivateRejectionFlags.flagSite p
    · subst s
      simp [flags]
    · simp [h]
  right_inv a := by
    apply Prod.ext
    · funext j s
      exact dite_eq_right s.property
    · funext j
      change (if _h : PrivateRejectionFlags.flagSite (I := Bool × I) p =
        PrivateRejectionFlags.flagSite p then a.2 j else a.1 j ⟨_, _h⟩) = _
      simp

/-- Address the native swap ports using the computed flag sites. This is
a reversible change of basis indexing and adds no copied flag register. -/
def layout : Output R I p ≃ Spectator R I p × Grid I p where
  toFun
    | ((((r, u), v), w), bank) =>
      (((r, w), (splitFlags p bank).1), pack p (splitFlags p bank).2 u v)
  invFun
    | (((r, w), spare), g) =>
      ((((r, fun i => g (i, .data)), fun i => g (i, .target)), w),
        (splitFlags p).symm (spare, fun i => g (i, .reject)))
  left_inv z := by
    rcases z with ⟨⟨⟨⟨r, u⟩, v⟩, w⟩, bank⟩
    change ((((r, u), v), w), (splitFlags p).symm (splitFlags p bank)) = _
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    rcases z with ⟨⟨⟨r, w⟩, spare⟩, g⟩
    have hb := (splitFlags p).apply_symm_apply (spare, fun i => g (i, .reject))
    have hg : pack p (fun i => g (i, .reject)) (fun i => g (i, .data))
        (fun i => g (i, .target)) = g := by
      funext ⟨i, s⟩
      cases s <;> rfl
    dsimp only
    rw [hb, hg]

def replacePerm : Equiv.Perm (Output R I p) :=
  (layout p).trans ((Equiv.prodCongr (Equiv.refl _) (gridSwap p)).trans (layout p).symm)

omit [DecidableEq R] in
/-- Zero flags leave both data blocks and the bank fixed. -/
theorem replacePerm_of_zero_flags (x : Output R I p) (h : flags p x.2 = 0) :
    replacePerm p x = x := by
  have hg : gridSwap p (layout p x).2 = (layout p x).2 := by
    funext ⟨i, b⟩
    have hf : (layout p x).2 (i, .reject) = 0 := congrFun h i
    change localSwap p (fun s => (layout p x).2 (i, s)) b = (layout p x).2 (i, b)
    change (if (layout p x).2 (i, .reject) = 1 then
      (layout p x).2 (i, otherPort b) else (layout p x).2 (i, b)) = _
    rw [hf, ite_eq_right zero_ne_one]
  change (layout p).symm ((layout p x).1, gridSwap p (layout p x).2) = x
  rw [hg]
  exact (layout p).symm_apply_apply x

noncomputable def nativeSwap (R : Type) [DecidableEq R] :
    Matrix (Output R I p) (Output R I p) ℂ :=
  ((1 : Matrix (Spectator R I p) (Spectator R I p) ℂ) ⊗ₖ
    (swapCircuit p I).op).submatrix (layout p) (layout p)

theorem nativeSwap_eq : nativeSwap (I := I) p R = Qudit.permMatrix (replacePerm p) := by
  ext y x
  rw [nativeSwap, Matrix.submatrix_apply, Matrix.kronecker_apply, swapCircuit_eq,
    Qudit.permMatrix_apply, Qudit.permMatrix_apply, Matrix.one_apply]
  have h : y = replacePerm p x ↔
      (layout p y).1 = (layout p x).1 ∧ (layout p y).2 = gridSwap p (layout p x).2 := by
    rw [← (layout p).apply_eq_iff_eq]
    have he : layout p (replacePerm p x) =
        ((layout p x).1, gridSwap p (layout p x).2) := by
      change layout p ((layout p).symm ((layout p x).1, gridSwap p (layout p x).2)) = _
      exact (layout p).apply_symm_apply _
    rw [he]
    rcases layout p y with ⟨a, b⟩
    simp only [Prod.mk.injEq]
  by_cases h₁ : (layout p y).1 = (layout p x).1 <;>
    by_cases h₂ : (layout p y).2 = gridSwap p (layout p x).2 <;> simp [h, h₁, h₂]

omit [DecidableEq R] in
theorem replacePerm_bank (x : Output R I p) : (replacePerm p x).2 = x.2 := by
  rcases x with ⟨⟨⟨⟨r, u⟩, v⟩, w⟩, bank⟩
  have h (i : I) : gridSwap p (pack p (flags p bank) u v) (i, .reject) =
      flags p bank i := by
    change (if flags p bank i = 1 then flags p bank i else flags p bank i) = _
    exact ite_self _
  change (splitFlags p).symm ((splitFlags p bank).1,
    fun i => gridSwap p (pack p (flags p bank) u v) (i, .reject)) = bank
  rw [funext h]
  exact (splitFlags p).symm_apply_apply bank

noncomputable def replaced (C D : Set (Word I p)) : Input R I p ↪ Output R I p :=
  (prepared p C D).trans (replacePerm p).toEmbedding

omit [DecidableEq R] in
/-- Each computed private flag either keeps its first and fifth dits or
exchanges them at the same coordinate. -/
theorem replaced_blocks (C D : Set (Word I p)) (r : R) (u v : Word I p) (w : Probe I p) :
    (replaced p C D (((r, u), v), w)).1.1 =
      ((r, if reject p C D w = 1 then v else u), if reject p C D w = 1 then u else v) := by
  by_cases h : reject p C D w = 1
  · rw [ite_eq_left h, ite_eq_left h]
    change ((r, fun i => if reject p C D w = 1 then v i else u i),
      fun i => if reject p C D w = 1 then u i else v i) = _
    simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    change ((r, fun i => if reject p C D w = 1 then v i else u i),
      fun i => if reject p C D w = 1 then u i else v i) = _
    simp [h]

variable [Fintype R]

/-- Physical composition of paired copies, private predicates and
the addressed replacement layer. -/
noncomputable def prepareAndReplace (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (Word I p)) : Matrix (Output R I p) (Input R I p) ℂ :=
  nativeSwap p R * prepare p R C D

theorem prepareAndReplace_eq (C D : Set (Word I p)) :
    prepareAndReplace p R C D = Matrix.basisInclusion (replaced p C D) := by
  ext y x
  rw [prepareAndReplace, nativeSwap_eq, prepare_eq, Matrix.mul_basisInclusion_apply,
    Qudit.permMatrix_apply]
  rfl

/-- Keep the whole unnormalized output on the sector of a specified flag
word. The native circuit itself can leave its flag sites coherent. -/
noncomputable def replacementBranch (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (Word I p)) (f : Word I p) : Matrix (Output R I p) (Input R I p) ℂ :=
  Matrix.diagonal (fun o : Output R I p => if flags p o.2 = f then (1 : ℂ) else 0) *
    prepareAndReplace p R C D

theorem replacementBranch_eq (C D : Set (Word I p)) (f : Word I p) :
    replacementBranch p R C D f =
      Matrix.basisInclusion (replaced (R := R) p C D) *
        Matrix.diagonal (fun x : Input R I p =>
          if (fun _ => reject p C D x.2) = f then (1 : ℂ) else 0) := by
  ext y x
  rw [replacementBranch, Matrix.diagonal_mul, prepareAndReplace_eq, Matrix.mul_diagonal]
  change (if flags p y.2 = f then (1 : ℂ) else 0) *
      (if y = replaced p C D x then 1 else 0) =
    (if y = replaced p C D x then 1 else 0) *
      (if (fun _ => reject p C D x.2) = f then 1 else 0)
  by_cases h : y = replaced p C D x
  · subst y
    have hf : flags p (replaced p C D x).2 = fun _ => reject p C D x.2 := by
      change flags p (replacePerm p (prepared p C D x)).2 = _
      rw [replacePerm_bank, prepared_flags]
    simp [hf]
  · simp [h]

/-- On the actual output image, the specified branch keeps exactly its
joint matrix entries. Inputs may be entangled with the live reference
or either probed/candidate block. No transcript is normalized. -/
theorem replacementBranch_map_on_image (C D : Set (Word I p)) (f : Word I p)
    (ρ : Matrix (Input R I p) (Input R I p) ℂ) (x y : Input R I p) :
    (KrausFamily.single (replacementBranch p R C D f)).map ρ
      (replaced p C D x) (replaced p C D y) =
    if (fun _ => reject p C D x.2) = f ∧ (fun _ => reject p C D y.2) = f then ρ x y else 0 := by
  rw [KrausFamily.map_single, replacementBranch_eq]
  let J := Matrix.basisInclusion (replaced (R := R) p C D)
  let F := Matrix.diagonal (fun a : Input R I p =>
    if (fun _ => reject p C D a.2) = f then (1 : ℂ) else 0)
  change ((J * F) * ρ * (J * F)ᴴ) (replaced p C D x) (replaced p C D y) = _
  rw [show (J * F) * ρ * (J * F)ᴴ = (J * (F * ρ * Fᴴ)) * Jᴴ by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
    Matrix.mul_conjTranspose_basisInclusion_apply_self, Matrix.basisInclusion_mul_apply_self]
  dsimp only [F]
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  by_cases hx : (fun _ => reject p C D x.2) = f <;>
    by_cases hy : (fun _ => reject p C D y.2) = f <;> simp [hx, hy]

/-- Addressed final instrument specialized to the two published probe codes. -/
noncomputable def publishedBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (f : Word I p) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  replacementBranch p R (zeroLabelCode α hα₀ d) (reedSolomon α (2 * d + 1)) f

end FTQCLean.AharonovBenOr.PairedReplacement
