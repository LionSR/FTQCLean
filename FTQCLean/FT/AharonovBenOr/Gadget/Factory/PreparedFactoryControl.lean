/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PreparedFactoryHead

/-!
# Live preliminary flags and the weighted phase interaction

On the clean third-block resource, an arbitrary late dit shift of the
fourth block can change the preliminary flag word. Both flag values
leave the uniform rotated third probe invariant under the controlled
interaction. The physical fourth register and compiler stay live.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

abbrev PreBank (I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  PrivateRejectionFlags.Bank I p
abbrev WithPreBank (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  PrivateRejectionFlags.ControlOutput (Spectators R I p) I p

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq (PrivateRejectionFlags.LiveData (Spectators R I p) I p) :=
  inferInstance
local instance : DecidableEq (Head R I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (WithPreBank R I p) := inferInstance

def liveTensor (ψ : R → ℂ) (a b c : Word I p → ℂ)
    (φ : Word I p → PreBank I p → ℂ) (e : Word I p → ℂ) (t : WithPreBank R I p) : ℂ :=
  ψ t.1.1.1.1.1.1 * a t.1.1.1.2 * b t.1.1.1.1.1.2 * c t.1.1.2 *
    φ t.1.2 t.2 * e t.1.1.1.1.2

private theorem graph_mulVec {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (f : A → B) (ψ : A → ℂ) (a : A) (b : B) :
    (Matrix.basisInclusion
        (⟨fun x => (x, f x), fun _ _ he => congrArg Prod.fst he⟩ : A ↪ A × B) *ᵥ ψ)
        (a, b) = if b = f a then ψ a else 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
  · change (if (a, b) = (a, f a) then (1 : ℂ) else 0) * ψ a = _
    simp [Prod.mk.injEq, ite_mul]
  · intro x _ hx
    change (if (a, b) = (x, f x) then (1 : ℂ) else 0) * ψ x = 0
    simp [Prod.mk.injEq, Ne.symm hx]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem perm_mulVec {A : Type} [Fintype A] [DecidableEq A] (e : Equiv.Perm A)
    (ψ : A → ℂ) (a : A) :
    (Qudit.permMatrix e *ᵥ ψ) a = ψ (e.symm a) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Qudit.permMatrix_apply, ← e.symm_apply_eq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq R] in
private theorem control_pull (g : Word I p) (s : Spectators R I p) (x y w : Word I p)
    (b : PreBank I p) :
    (PrivateRejectionFlags.controlPerm p g).symm
        ((((s, x), y), w), b) =
      ((((s, x), y - FlaggedCoupling.offset p g (PrivateRejectionFlags.flags p b) x), w), b) := by
  change ((((s, x), y - FlaggedCoupling.offset p g (PrivateRejectionFlags.flags p b) x), w),
    (PrivateRejectionFlags.splitFlags p).symm (PrivateRejectionFlags.splitFlags p b)) = _
  rw [Equiv.symm_apply_apply]

variable [Fintype R]

/-- Keep the entire preliminary bank for the computed fourth word. -/
noncomputable def recordedFourth (C : Set (Word I p)) (β : Word I p → ℂ)
    (w : Word I p) (bank : PreBank I p) : ℂ :=
  if bank = (fun _ => PrivateRejectionFlags.finishedLane p C w) then β w else 0

private theorem prep_tensor (C : Set (Word I p)) (ψ : R → ℂ) (a b c β e : Word I p → ℂ) :
    PrivateRejectionFlags.prepare p (PrivateRejectionFlags.LiveData (Spectators R I p) I p)
      C *ᵥ headTensor p ψ a b c β e =
        liveTensor p ψ a b c (recordedFourth p C β) e := by
  rw [PrivateRejectionFlags.prepare_eq]
  funext ⟨x, bank⟩
  let f : Head R I p → PreBank I p :=
    fun a => fun _ => PrivateRejectionFlags.finishedLane p C a.2
  have hg :
      (Matrix.basisInclusion (PrivateRejectionFlags.prepared p (C : Set (Word I p))) *ᵥ
        headTensor p ψ a b c β e) (x, bank) =
      (if bank = f x then headTensor p ψ a b c β e x else 0) :=
    graph_mulVec f _ x bank
  rw [hg]
  dsimp only [f]
  by_cases h : bank = fun _ => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) x.2
  · simp [h, headTensor, liveTensor, recordedFourth]
  · simp [h, liveTensor, recordedFourth]

/-- For any fourth input, its compiled flags are uniform on a fixed
fourth word. The resulting controlled addition preserves any third
ket invariant under the rotated first-block code. -/
theorem preparedControl_invariant (C : Set (Word I p)) (D : AddSubgroup (Word I p))
    (ψ : R → ℂ) (b c β e : Word I p → ℂ)
    (hc : ∀ y t, t ∈ D → c (y - t) = c y) :
    PrivateRejectionFlags.prepareAndControl p (Spectators R I p) C 1 *ᵥ
        headTensor p ψ (syndromeTarget D) b c β e =
      liveTensor p ψ (syndromeTarget D) b c (recordedFourth p C β) e := by
  rw [PrivateRejectionFlags.prepareAndControl, ← Matrix.mulVec_mulVec, prep_tensor,
    PrivateRejectionFlags.nativeControl_eq]
  funext ⟨⟨⟨⟨s, x⟩, y⟩, w⟩, bank⟩
  rw [perm_mulVec, control_pull]
  let off := FlaggedCoupling.offset p 1 (PrivateRejectionFlags.flags p bank) x
  change ψ s.1.1 * syndromeTarget D x * b s.1.2 * c (y - off) *
      recordedFourth p C β w bank * e s.2 =
    ψ s.1.1 * syndromeTarget D x * b s.1.2 * c y * recordedFourth p C β w bank * e s.2
  by_cases hx : x ∈ D
  · by_cases hb : bank = fun _ => PrivateRejectionFlags.finishedLane p C w
    · have hflags : PrivateRejectionFlags.flags p bank =
          fun _ => PrivateRejectionFlags.reject p C w := by rw [hb]; rfl
      have hoff : off ∈ D := by
        rcases reject_binary p C w with hz | hz
        · have h : off = x := by
            funext i
            simp [off, FlaggedCoupling.offset, FlaggedCoupling.increment, hflags, hz]
          exact h ▸ hx
        · have h : off = 0 := by
            funext i
            simp [off, FlaggedCoupling.offset, FlaggedCoupling.increment, hflags, hz]
          exact h ▸ D.zero_mem
      rw [hc y off hoff]
    · simp [recordedFourth, hb]
  · have hz : syndromeTarget D x = 0 := ite_eq_right hx
    simp [hz]

/-- The physical control acts trivially on the clean first and third
blocks if the preliminary flag source feeds only all-accept flags.
The fourth word and the full bank need not be ideal. -/
theorem nativeControl_zeroFlags (D : AddSubgroup (Word I p)) (ψ : R → ℂ)
    (b e : Word I p → ℂ) (φ : Word I p → PreBank I p → ℂ)
    (hφ : ∀ w bank, PrivateRejectionFlags.flags p bank ≠ 0 → φ w bank = 0) :
    PrivateRejectionFlags.nativeControl p (Spectators R I p) 1 *ᵥ
        liveTensor p ψ (syndromeTarget D) b (syndromeTarget D) φ e =
      liveTensor p ψ (syndromeTarget D) b (syndromeTarget D) φ e := by
  rw [PrivateRejectionFlags.nativeControl_eq]
  funext ⟨⟨⟨⟨s, x⟩, y⟩, w⟩, bank⟩
  rw [perm_mulVec, control_pull]
  by_cases hb : PrivateRejectionFlags.flags p bank = 0
  · have hoff : FlaggedCoupling.offset p 1 (PrivateRejectionFlags.flags p bank) x = x := by
      funext i
      simp [FlaggedCoupling.offset, FlaggedCoupling.increment, hb]
    rw [hoff]
    by_cases hx : x ∈ D
    · have h := shifted_sub p D 0 y x hx
      simp only [shifted_zero] at h
      simp only [liveTensor, h]
    · have hz : syndromeTarget D x = 0 := ite_eq_right hx
      simp [liveTensor, hz]
  · simp [liveTensor, hφ w bank hb]

/-- The clean uniform third ket is the special case of a translated
fourth resource whose third-to-fourth SUM has already factored. -/
theorem preparedControl_tensor (C D : AddSubgroup (Word I p)) (u : Word I p)
    (ψ : R → ℂ) (b e : Word I p → ℂ) :
    PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
        headTensor p ψ (syndromeTarget D) b (syndromeTarget D) (shifted p C u) e =
      liveTensor p ψ (syndromeTarget D) b (syndromeTarget D) (probeProfile p C u) e := by
  apply preparedControl_invariant
  simpa only [shifted_zero] using shifted_sub p D 0

/-- For a fixed fourth word, an eigenphase under accepted third-block
translations appears on the first block. A rejecting flag disables
the addition. The fourth word is still present in the output. -/
theorem preparedControl_eigen_slice (C : Set (Word I p)) (D : AddSubgroup (Word I p))
    (ψ : R → ℂ) (b γ e : Word I p → ℂ) (w : Word I p) (χ : Word I p → ℂ)
    (hγ : ∀ y t, t ∈ D → γ (y - t) = χ t * γ y) :
    PrivateRejectionFlags.prepareAndControl p (Spectators R I p) C 1 *ᵥ
      headTensor p ψ (syndromeTarget D) b γ (Pi.single w 1) e =
    liveTensor p ψ (fun x => if PrivateRejectionFlags.reject p C w = 0 then
      χ x * syndromeTarget D x else syndromeTarget D x) b γ
      (recordedFourth p C (Pi.single w 1)) e := by
  rw [PrivateRejectionFlags.prepareAndControl, ← Matrix.mulVec_mulVec, prep_tensor,
    PrivateRejectionFlags.nativeControl_eq]
  funext ⟨⟨⟨⟨s, x⟩, y⟩, v⟩, bank⟩
  rw [perm_mulVec, control_pull]
  let off := FlaggedCoupling.offset p 1 (PrivateRejectionFlags.flags p bank) x
  change ψ s.1.1 * syndromeTarget D x * b s.1.2 * γ (y - off) *
      recordedFourth p C (Pi.single w 1) v bank * e s.2 =
    ψ s.1.1 * (if PrivateRejectionFlags.reject p C w = 0 then
      χ x * syndromeTarget D x else syndromeTarget D x) * b s.1.2 * γ y *
      recordedFourth p C (Pi.single w 1) v bank * e s.2
  by_cases hv : v = w
  · subst v
    by_cases hb : bank = fun _ => PrivateRejectionFlags.finishedLane p C w
    · have hflags : PrivateRejectionFlags.flags p bank =
          fun _ => PrivateRejectionFlags.reject p C w := by rw [hb]; rfl
      rcases reject_binary p C w with hz | hz
      · have h : off = x := by
          funext i
          simp [off, FlaggedCoupling.offset, FlaggedCoupling.increment, hflags, hz]
        rw [ite_eq_left hz, h]
        by_cases hx : x ∈ D
        · rw [hγ y x hx]; ring
        · have he : syndromeTarget D x = 0 := ite_eq_right hx
          simp [he]
      · have h : off = 0 := by
          funext i
          simp [off, FlaggedCoupling.offset, FlaggedCoupling.increment, hflags, hz]
        simp [h, hz]
    · simp [recordedFourth, hb]
  · simp [recordedFourth, Pi.single_eq_of_ne hv]

/-- The live complement of the first data word at the inverse
rotation. It includes the complete preliminary bank. -/
abbrev FirstRest (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  (((Spectators R I p × Word I p) × Word I p) × PreBank I p)

/-- Reindex the exact allocated layout to separate the first word. -/
def focusFirst : WithPreBank R I p ≃ Word I p × FirstRest R I p where
  toFun
    | ((((s, x), y), w), b) => (x, (((s, y), w), b))
  invFun
    | (x, (((s, y), w), b)) => ((((s, x), y), w), b)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fix all output words except the first block. -/
def firstSlice (φ : WithPreBank R I p → ℂ) (s : Spectators R I p)
    (y w : Word I p) (bank : PreBank I p) (x : Word I p) : ℂ :=
  φ ((((s, x), y), w), bank)

/-- The literal adjoint of the onsite weighted rotation on the first
block. The third probe stays in its rotated basis for the paired test. -/
noncomputable def undoFirst (w : I → (ZMod p)ˣ) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  lift (weightedFourierCircuit p w).adjoint.op (focusFirst p) (focusFirst p)

/-- An addressed first-word operator in the live output layout. The
reference and every probe and flag register remain spectators. -/
noncomputable def firstBlockOp (A : Matrix (Word I p) (Word I p) ℂ) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  lift A (focusFirst p) (focusFirst p)

theorem firstBlockOp_mul (A B : Matrix (Word I p) (Word I p) ℂ) :
    firstBlockOp p (R := R) (A * B) = firstBlockOp p A * firstBlockOp p B :=
  lift_mul A B (focusFirst p)

theorem firstBlockOp_slice (A : Matrix (Word I p) (Word I p) ℂ) (φ : WithPreBank R I p → ℂ)
    (s : Spectators R I p) (y w : Word I p) (bank : PreBank I p) :
    firstSlice p (firstBlockOp p A *ᵥ φ) s y w bank = A *ᵥ firstSlice p φ s y w bank := by
  funext x
  exact lift_mulVec_fiber A (focusFirst p) (focusFirst p) φ ((((s, x), y), w), bank)

theorem undoFirst_slice (w : I → (ZMod p)ˣ) (φ : WithPreBank R I p → ℂ)
    (s : Spectators R I p) (y v : Word I p) (bank : PreBank I p) :
    firstSlice p (undoFirst p w *ᵥ φ) s y v bank =
      (weightedFourierCircuit p w).adjoint.op *ᵥ firstSlice p φ s y v bank :=
  firstBlockOp_slice p _ φ s y v bank

/-- A nonzero output of the inverse rotation has a nonzero input
with the same fixed probe, bank, and spectator record. -/
theorem undoFirst_exists_input (weights : I → (ZMod p)ˣ) (φ : WithPreBank R I p → ℂ)
    (s : Spectators R I p) (y w : Word I p) (bank : PreBank I p) (x : Word I p)
    (ho : firstSlice p (undoFirst p weights *ᵥ φ) s y w bank x ≠ 0) :
    ∃ z, φ ((((s, z), y), w), bank) ≠ 0 := by
  by_contra! hz
  have h : firstSlice p φ s y w bank = 0 := funext hz
  rw [undoFirst_slice, h, Matrix.mulVec_zero] at ho
  exact ho rfl

theorem nativeControl_firstSlice (g : Word I p) (ψ : R → ℂ)
    (a b c e : Word I p → ℂ) (φ : Word I p → PreBank I p → ℂ)
    (s : Spectators R I p) (y w : Word I p) (bank : PreBank I p) :
    firstSlice p (PrivateRejectionFlags.nativeControl p (Spectators R I p) g *ᵥ
        liveTensor p ψ a b c φ e) s y w bank =
      fun x => ψ s.1.1 * a x * b s.1.2 *
        c (y - FlaggedCoupling.offset p g (PrivateRejectionFlags.flags p bank) x) *
        φ w bank * e s.2 := by
  rw [PrivateRejectionFlags.nativeControl_eq]
  funext x
  rw [firstSlice, perm_mulVec, control_pull]
  rfl

/-- On an arbitrary coherent head ket whose fourth words pass the
preliminary check, the physical controlled addition pulls back along
unconditional SUM on the active sector. All work registers are retained. -/
theorem preparedControl_pass_slice (C : Set (Word I p)) (φ : Head R I p → ℂ)
    (hφ : ∀ t, φ t ≠ 0 → PrivateRejectionFlags.reject p C t.2 = 0)
    (s : Spectators R I p) (y w : Word I p) (bank : PreBank I p) :
    firstSlice p (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) C 1 *ᵥ φ)
      s y w bank = fun x => if bank = (fun _ => PrivateRejectionFlags.finishedLane p C w)
        then φ (((s, x), y - x), w) else 0 := by
  rw [PrivateRejectionFlags.prepareAndControl, ← Matrix.mulVec_mulVec,
    PrivateRejectionFlags.nativeControl_eq]
  funext x
  rw [firstSlice, perm_mulVec, control_pull, PrivateRejectionFlags.prepare_eq]
  let off := FlaggedCoupling.offset p 1 (PrivateRejectionFlags.flags p bank) x
  let z : Head R I p := (((s, x), y - off), w)
  let f : Head R I p → PreBank I p := fun t => fun _ => PrivateRejectionFlags.finishedLane p C t.2
  have hg : (Matrix.basisInclusion (PrivateRejectionFlags.prepared p C) *ᵥ φ) (z, bank) =
      if bank = f z then φ z else 0 := graph_mulVec f φ z bank
  change (Matrix.basisInclusion (PrivateRejectionFlags.prepared p C) *ᵥ φ) (z, bank) = _
  rw [hg]
  change (if bank = (fun _ => PrivateRejectionFlags.finishedLane p C w) then φ z else 0) = _
  split_ifs with hb
  · by_cases hw : PrivateRejectionFlags.reject p C w = 0
    · have ho : off = x := by
        funext i
        have hflags := congrFun (congrArg (PrivateRejectionFlags.flags p) hb) i
        change PrivateRejectionFlags.flags p bank i = PrivateRejectionFlags.reject p C w at hflags
        simp [off, FlaggedCoupling.offset, FlaggedCoupling.increment, hflags, hw]
      simp only [z, ho]
    · have hleft : φ z = 0 := by
        by_contra h
        exact hw (hφ z h)
      have hright : φ (((s, x), y - x), w) = 0 := by
        by_contra h
        exact hw (hφ _ h)
      rw [hleft, hright]
  · rfl

/-- A clean fourth resource enables the actual controlled SUM. At a
fixed third record it multiplies the first ket by the corresponding
coset mask, for any first and second amplitudes. -/
theorem preparedControl_cleanFourth_firstSlice (C D : AddSubgroup (Word I p))
    (ψ : R → ℂ) (a b e : Word I p → ℂ) (s : Spectators R I p)
    (y w : Word I p) (bank : PreBank I p) :
    firstSlice p (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
      (C : Set (Word I p)) 1 *ᵥ headTensor p ψ a b (syndromeTarget D) (syndromeTarget C) e)
      s y w bank = fun x => ψ s.1.1 * a x * b s.1.2 * syndromeTarget D (y - x) *
        probeProfile p C 0 w bank * e s.2 := by
  rw [PrivateRejectionFlags.prepareAndControl, ← Matrix.mulVec_mulVec, prep_tensor,
    nativeControl_firstSlice]
  have hprofile : recordedFourth p (C : Set (Word I p)) (syndromeTarget C) =
      probeProfile p C 0 := by
    unfold recordedFourth probeProfile
    rw [shifted_zero]
  rw [hprofile]
  by_cases h : probeProfile p C 0 w bank = 0
  · simp [h]
  · have hflag := profile_flags p C 0 w bank h
    have hz := PrivateRejectionFlags.reject_of_near p (C : Set (Word I p)) 0 0 C.zero_mem
      (by simp)
    rw [hz] at hflag
    have hoff (x : Word I p) :
        FlaggedCoupling.offset p 1 (PrivateRejectionFlags.flags p bank) x = x := by
      funext i
      simp [FlaggedCoupling.offset, FlaggedCoupling.increment, hflag]
    funext x
    rw [hoff]

/-- With at most one possibly faulty lane, conditional coupling only
multiplies a rotated first-block slice by a function of that lane's dit. -/
theorem nativeControl_oneFlag_slice (D : AddSubgroup (Word I p)) (ψ : R → ℂ)
    (b e : Word I p → ℂ) (φ : Word I p → PreBank I p → ℂ)
    (s : Spectators R I p) (y w : Word I p) (bank : PreBank I p) (j : I)
    (hb : ∀ i ≠ j, PrivateRejectionFlags.flags p bank i = 0) :
    firstSlice p (PrivateRejectionFlags.nativeControl p (Spectators R I p) 1 *ᵥ
        liveTensor p ψ (syndromeTarget D) b (syndromeTarget D) φ e) s y w bank =
      fun x => (ψ s.1.1 * b s.1.2 *
        syndromeTarget D (y - Pi.single j
          (FlaggedCoupling.increment p 1 (PrivateRejectionFlags.flags p bank j) (x j) - x j)) *
        φ w bank * e s.2) * syndromeTarget D x := by
  rw [nativeControl_firstSlice]
  funext x
  let δ : Word I p := Pi.single j
    (FlaggedCoupling.increment p 1 (PrivateRejectionFlags.flags p bank j) (x j) - x j)
  have hoff : FlaggedCoupling.offset p 1 (PrivateRejectionFlags.flags p bank) x = x + δ := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [δ, FlaggedCoupling.offset]
    · simp [δ, FlaggedCoupling.offset, FlaggedCoupling.increment, hb i hi, hi]
  by_cases hx : x ∈ D
  · have h' : syndromeTarget D (y - (x + δ)) = syndromeTarget D (y - δ) := by
      rw [show y - (x + δ) = (y - δ) - x by abel]
      simpa only [shifted_zero] using shifted_sub p D 0 (y - δ) x hx
    rw [hoff]
    rw [h']
    ring
  · have hz : syndromeTarget D x = 0 := ite_eq_right hx
    simp [hz]

theorem undoFirst_tensor (w : I → (ZMod p)ˣ) (ψ : R → ℂ)
    (a b c : Word I p → ℂ) (φ : Word I p → PreBank I p → ℂ) (e : Word I p → ℂ) :
    undoFirst p w *ᵥ liveTensor p ψ a b c φ e =
      liveTensor p ψ ((weightedFourierCircuit p w).adjoint.op *ᵥ a) b c φ e := by
  have hProduct : liveTensor p ψ a b c φ e = fun t =>
      a (focusFirst p t).1 * (ψ (focusFirst p t).2.1.1.1.1.1 *
        b (focusFirst p t).2.1.1.1.1.2 * c (focusFirst p t).2.1.1.2 *
        φ (focusFirst p t).2.1.2 (focusFirst p t).2.2 * e (focusFirst p t).2.1.1.1.2) := by
    funext t
    dsimp [liveTensor, focusFirst]
    ring
  rw [undoFirst, hProduct,
    lift_mulVec (weightedFourierCircuit p w).adjoint.op (focusFirst (R := R) p)
      (focusFirst p) a
      (fun z => ψ z.1.1.1.1.1 * b z.1.1.1.1.2 * c z.1.1.2 * φ z.1.2 z.2 * e z.1.1.1.2)]
  funext t
  dsimp [focusFirst, liveTensor]
  ring

end FTQCLean.AharonovBenOr.PreparedFactory
