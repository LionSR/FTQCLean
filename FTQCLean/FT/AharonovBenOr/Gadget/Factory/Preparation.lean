/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.HeadPreparation

/-!
# The factory with physical flags and probes

Preparation, probes, flags and weighted phase of the verified-zero factory as one physical
instrument.
-/

open Matrix

/-!
## Live preliminary flags and the weighted phase interaction

On the clean third-block resource, an arbitrary late dit shift of the
fourth block can change the preliminary flag word. Both flag values
leave the uniform rotated third probe invariant under the controlled
interaction. The physical fourth register and compiler stay live.
-/

section

open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

abbrev PreBank (I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  PrivateRejectionFlags.Bank I p

abbrev WithPreBank (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  PrivateRejectionFlags.ControlOutput (Spectators R I p) I p

local instance : DecidableEq (DitWord I p) := inferInstance
local instance : DecidableEq (Spectators R I p) := inferInstance

local instance : DecidableEq (PrivateRejectionFlags.LiveData (Spectators R I p) I p) :=
  inferInstance

local instance : DecidableEq (Head R I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (WithPreBank R I p) := inferInstance

def liveTensor (ψ : R → ℂ) (a b c : DitWord I p → ℂ)
    (φ : DitWord I p → PreBank I p → ℂ) (e : DitWord I p → ℂ) (t : WithPreBank R I p) : ℂ :=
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
private theorem control_pull (g : DitWord I p) (s : Spectators R I p) (x y w : DitWord I p)
    (b : PreBank I p) :
    (PrivateRejectionFlags.controlPerm p g).symm
        ((((s, x), y), w), b) =
      ((((s, x), y - FlaggedCoupling.offset p g (PrivateRejectionFlags.flags p b) x), w), b) := by
  change ((((s, x), y - FlaggedCoupling.offset p g (PrivateRejectionFlags.flags p b) x), w),
    (PrivateRejectionFlags.splitFlags p).symm (PrivateRejectionFlags.splitFlags p b)) = _
  rw [Equiv.symm_apply_apply]

variable [Fintype R]

/-- Keep the entire preliminary bank for the computed fourth word. -/
noncomputable def recordedFourth (C : Set (DitWord I p)) (β : DitWord I p → ℂ)
    (w : DitWord I p) (bank : PreBank I p) : ℂ :=
  if bank = (fun _ => PrivateRejectionFlags.finishedLane p C w) then β w else 0

private theorem prep_tensor (C : Set (DitWord I p)) (ψ : R → ℂ) (a b c β e : DitWord I p → ℂ) :
    PrivateRejectionFlags.prepare p (PrivateRejectionFlags.LiveData (Spectators R I p) I p)
      C *ᵥ headTensor p ψ a b c β e =
        liveTensor p ψ a b c (recordedFourth p C β) e := by
  rw [PrivateRejectionFlags.prepare_eq]
  funext ⟨x, bank⟩
  let f : Head R I p → PreBank I p :=
    fun a => fun _ => PrivateRejectionFlags.finishedLane p C a.2
  have hg :
      (Matrix.basisInclusion (PrivateRejectionFlags.prepared p (C : Set (DitWord I p))) *ᵥ
        headTensor p ψ a b c β e) (x, bank) =
      (if bank = f x then headTensor p ψ a b c β e x else 0) :=
    graph_mulVec f _ x bank
  rw [hg]
  dsimp only [f]
  by_cases h : bank = fun _ => PrivateRejectionFlags.finishedLane p (C : Set (DitWord I p)) x.2
  · simp [h, headTensor, liveTensor, recordedFourth]
  · simp [h, liveTensor, recordedFourth]

/-- For any fourth input, its compiled flags are uniform on a fixed
fourth word. The resulting controlled addition preserves any third
ket invariant under the rotated first-block code. -/
theorem preparedControl_invariant (C : Set (DitWord I p)) (D : AddSubgroup (DitWord I p))
    (ψ : R → ℂ) (b c β e : DitWord I p → ℂ)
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
theorem nativeControl_zeroFlags (D : AddSubgroup (DitWord I p)) (ψ : R → ℂ)
    (b e : DitWord I p → ℂ) (φ : DitWord I p → PreBank I p → ℂ)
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
theorem preparedControl_tensor (C D : AddSubgroup (DitWord I p)) (u : DitWord I p)
    (ψ : R → ℂ) (b e : DitWord I p → ℂ) :
    PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (DitWord I p)) 1 *ᵥ
        headTensor p ψ (syndromeTarget D) b (syndromeTarget D) (shifted p C u) e =
      liveTensor p ψ (syndromeTarget D) b (syndromeTarget D) (probeProfile p C u) e := by
  apply preparedControl_invariant
  simpa only [shifted_zero] using shifted_sub p D 0

/-- For a fixed fourth word, an eigenphase under accepted third-block
translations appears on the first block. A rejecting flag disables
the addition. The fourth word is still present in the output. -/
theorem preparedControl_eigen_slice (C : Set (DitWord I p)) (D : AddSubgroup (DitWord I p))
    (ψ : R → ℂ) (b γ e : DitWord I p → ℂ) (w : DitWord I p) (χ : DitWord I p → ℂ)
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
  (((Spectators R I p × DitWord I p) × DitWord I p) × PreBank I p)

/-- Reindex the exact allocated layout to separate the first word. -/
def focusFirst : WithPreBank R I p ≃ DitWord I p × FirstRest R I p where
  toFun
    | ((((s, x), y), w), b) => (x, (((s, y), w), b))
  invFun
    | (x, (((s, y), w), b)) => ((((s, x), y), w), b)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fix all output words except the first block. -/
def firstSlice (φ : WithPreBank R I p → ℂ) (s : Spectators R I p)
    (y w : DitWord I p) (bank : PreBank I p) (x : DitWord I p) : ℂ :=
  φ ((((s, x), y), w), bank)

/-- The literal adjoint of the onsite weighted rotation on the first
block. The third probe stays in its rotated basis for the paired test. -/
noncomputable def undoFirst (w : I → (ZMod p)ˣ) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  lift (weightedFourierCircuit p w).adjoint.op (focusFirst p) (focusFirst p)

/-- An addressed first-word operator in the live output layout. The
reference and every probe and flag register remain spectators. -/
noncomputable def firstBlockOp (A : Matrix (DitWord I p) (DitWord I p) ℂ) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  lift A (focusFirst p) (focusFirst p)

theorem firstBlockOp_mul (A B : Matrix (DitWord I p) (DitWord I p) ℂ) :
    firstBlockOp p (R := R) (A * B) = firstBlockOp p A * firstBlockOp p B :=
  lift_mul A B (focusFirst p)

theorem firstBlockOp_slice (A : Matrix (DitWord I p) (DitWord I p) ℂ) (φ : WithPreBank R I p → ℂ)
    (s : Spectators R I p) (y w : DitWord I p) (bank : PreBank I p) :
    firstSlice p (firstBlockOp p A *ᵥ φ) s y w bank = A *ᵥ firstSlice p φ s y w bank := by
  funext x
  exact lift_mulVec_fiber A (focusFirst p) (focusFirst p) φ ((((s, x), y), w), bank)

theorem undoFirst_slice (w : I → (ZMod p)ˣ) (φ : WithPreBank R I p → ℂ)
    (s : Spectators R I p) (y v : DitWord I p) (bank : PreBank I p) :
    firstSlice p (undoFirst p w *ᵥ φ) s y v bank =
      (weightedFourierCircuit p w).adjoint.op *ᵥ firstSlice p φ s y v bank :=
  firstBlockOp_slice p _ φ s y v bank

/-- A nonzero output of the inverse rotation has a nonzero input
with the same fixed probe, bank, and spectator record. -/
theorem undoFirst_exists_input (weights : I → (ZMod p)ˣ) (φ : WithPreBank R I p → ℂ)
    (s : Spectators R I p) (y w : DitWord I p) (bank : PreBank I p) (x : DitWord I p)
    (ho : firstSlice p (undoFirst p weights *ᵥ φ) s y w bank x ≠ 0) :
    ∃ z, φ ((((s, z), y), w), bank) ≠ 0 := by
  by_contra! hz
  have h : firstSlice p φ s y w bank = 0 := funext hz
  rw [undoFirst_slice, h, Matrix.mulVec_zero] at ho
  exact ho rfl

theorem nativeControl_firstSlice (g : DitWord I p) (ψ : R → ℂ)
    (a b c e : DitWord I p → ℂ) (φ : DitWord I p → PreBank I p → ℂ)
    (s : Spectators R I p) (y w : DitWord I p) (bank : PreBank I p) :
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
theorem preparedControl_pass_slice (C : Set (DitWord I p)) (φ : Head R I p → ℂ)
    (hφ : ∀ t, φ t ≠ 0 → PrivateRejectionFlags.reject p C t.2 = 0)
    (s : Spectators R I p) (y w : DitWord I p) (bank : PreBank I p) :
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
theorem preparedControl_cleanFourth_firstSlice (C D : AddSubgroup (DitWord I p))
    (ψ : R → ℂ) (a b e : DitWord I p → ℂ) (s : Spectators R I p)
    (y w : DitWord I p) (bank : PreBank I p) :
    firstSlice p (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
      (C : Set (DitWord I p)) 1 *ᵥ headTensor p ψ a b (syndromeTarget D) (syndromeTarget C) e)
      s y w bank = fun x => ψ s.1.1 * a x * b s.1.2 * syndromeTarget D (y - x) *
        probeProfile p C 0 w bank * e s.2 := by
  rw [PrivateRejectionFlags.prepareAndControl, ← Matrix.mulVec_mulVec, prep_tensor,
    nativeControl_firstSlice]
  have hprofile : recordedFourth p (C : Set (DitWord I p)) (syndromeTarget C) =
      probeProfile p C 0 := by
    unfold recordedFourth probeProfile
    rw [shifted_zero]
  rw [hprofile]
  by_cases h : probeProfile p C 0 w bank = 0
  · simp [h]
  · have hflag := profile_flags p C 0 w bank h
    have hz := PrivateRejectionFlags.reject_of_near p (C : Set (DitWord I p)) 0 0 C.zero_mem
      (by simp)
    rw [hz] at hflag
    have hoff (x : DitWord I p) :
        FlaggedCoupling.offset p 1 (PrivateRejectionFlags.flags p bank) x = x := by
      funext i
      simp [FlaggedCoupling.offset, FlaggedCoupling.increment, hflag]
    funext x
    rw [hoff]

/-- With at most one possibly faulty lane, conditional coupling only
multiplies a rotated first-block slice by a function of that lane's dit. -/
theorem nativeControl_oneFlag_slice (D : AddSubgroup (DitWord I p)) (ψ : R → ℂ)
    (b e : DitWord I p → ℂ) (φ : DitWord I p → PreBank I p → ℂ)
    (s : Spectators R I p) (y w : DitWord I p) (bank : PreBank I p) (j : I)
    (hb : ∀ i ≠ j, PrivateRejectionFlags.flags p bank i = 0) :
    firstSlice p (PrivateRejectionFlags.nativeControl p (Spectators R I p) 1 *ᵥ
        liveTensor p ψ (syndromeTarget D) b (syndromeTarget D) φ e) s y w bank =
      fun x => (ψ s.1.1 * b s.1.2 *
        syndromeTarget D (y - Pi.single j
          (FlaggedCoupling.increment p 1 (PrivateRejectionFlags.flags p bank j) (x j) - x j)) *
        φ w bank * e s.2) * syndromeTarget D x := by
  rw [nativeControl_firstSlice]
  funext x
  let δ : DitWord I p := Pi.single j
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
    (a b c : DitWord I p → ℂ) (φ : DitWord I p → PreBank I p → ℂ) (e : DitWord I p → ℂ) :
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

end

/-!
## Integrated native preparation, probes, and replacement

All five resources use the same native zero encoder. The fourth shift
parameter is an optional fault at the resource boundary. The actual
paired compiler receives blocks two and three, and the actual
elementary replacement keeps the other registers live.
-/

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

abbrev TailReference (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  (R × DitWord I p) × PreBank I p

abbrev TailInput (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  PairedReplacement.Input (TailReference R I p) I p

abbrev TailOutput (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  ElementaryReplacement.WithWork (TailReference R I p) I p

local instance : DecidableEq (DitWord I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (TailReference R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (TailInput R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output (TailReference R I p) I p) := inferInstance

/-- Only relabel wires. Blocks 2 and 3 become the paired probe input.
Fourth block and preliminary predicate workspace remain in the live reference. -/
def tailLayout : WithPreBank R I p ≃ TailInput R I p where
  toFun
    | ((((((r, b), e), a), c), w), bank) =>
      (((((r, w), bank), a), e), PairedReplacement.packProbe p b c)
  invFun
    | (((((r, w), bank), a), e), raw) =>
      ((((((r, fun i => raw (false, i)), e), a), fun i => raw (true, i)), w), bank)
  left_inv _ := rfl
  right_inv t := by
    rcases t with ⟨⟨⟨⟨⟨r, w⟩, bank⟩, a⟩, e⟩, raw⟩
    change (((((r, w), bank), a), e),
      PairedReplacement.packProbe p (fun i => raw (false, i)) (fun i => raw (true, i))) = _
    refine Prod.ext rfl ?_
    funext ⟨j, i⟩
    cases j <;> rfl

/-- The literal probe circuit on a prepared five-block input matrix. -/
noncomputable def beforeTail (α : DitWord I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (A : Matrix (Head R I p) R ℂ) :
    Matrix (WithPreBank R I p) R ℂ :=
  let w := polynomialFourierWeights p α hα h₀
  undoFirst p w *
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
      (zeroLabelCode α h₀ d : Set (DitWord I p)) 1 *
        (rotate13 p w * (sum34 p * (sum12 p * A))))

/-- Physical sequence up to the input to the paired compiler. -/
noncomputable def nativeBeforeTail (R : Type) [Fintype R] [DecidableEq R]
    (α : DitWord I p) (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (u : DitWord I p) : Matrix (WithPreBank R I p) R ℂ :=
  beforeTail p α hα h₀ d (attachHead p R α hα h₀ e u)

/-- Exact joint amplitudes in the physical layout at the final paired
test. All preliminary flags, words, and the reference are retained. -/
noncomputable def complementaryTailKet (α : DitWord I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (u : DitWord I p) (ψ : R → ℂ) : TailInput R I p → ℂ :=
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
      (probeProfile p C u) (syndromeTarget C) ∘ (tailLayout p).symm

theorem nativeBeforeTail_mulVec_of_lt (α : DitWord I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (u : DitWord I p) (ψ : R → ℂ) :
    nativeBeforeTail p R α hα h₀ e u *ᵥ ψ =
      complementaryTailKet p α h₀ d u ψ ∘ tailLayout p := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let U := weightedFourierCircuit p (polynomialFourierWeights p α hα h₀)
  have hU : U.op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_target α hα h₀ hd
  have hInv : U.adjoint.op *ᵥ syndromeTarget D = syndromeTarget C := by
    rw [← hU, Matrix.mulVec_mulVec, QuantumCircuit.UnitaryCircuit.op_adjoint]
    have hu : U.opᴴ * U.op = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
    rw [hu, Matrix.one_mulVec]
  change (undoFirst p (polynomialFourierWeights p α hα h₀) *
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
      (C : Set (DitWord I p)) 1 * nativeHead p R α hα h₀ e u)) *ᵥ ψ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, nativeHead_mulVec_of_lt p α hα h₀ e hd]
  change undoFirst p (polynomialFourierWeights p α hα h₀) *ᵥ
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (DitWord I p)) 1 *ᵥ
      headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
        (shifted p C u) (syndromeTarget C)) = _
  rw [preparedControl_tensor p C D u ψ (syndromeTarget C) (syndromeTarget C), undoFirst_tensor]
  change liveTensor p ψ (U.adjoint.op *ᵥ syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
      (probeProfile p C u) (syndromeTarget C) = _
  rw [hInv]
  funext t
  change _ = liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
      (probeProfile p C u) (syndromeTarget C) ((tailLayout p).symm (tailLayout p t))
  rw [Equiv.symm_apply_apply]

/-- Exact joint amplitudes in the physical layout at the final paired
test. All preliminary flags, words, and the reference are retained. -/
noncomputable def tailKet (α : DitWord I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (u : DitWord I p) (ψ : R → ℂ) : TailInput R I p → ℂ :=
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
      (probeProfile p C u) (syndromeTarget C) ∘ (tailLayout p).symm

theorem nativeBeforeTail_mulVec (α : DitWord I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u : DitWord I p) (ψ : R → ℂ) :
    nativeBeforeTail p R α hα h₀ e u *ᵥ ψ =
      tailKet p α h₀ d u ψ ∘ tailLayout p := by
  rw [nativeBeforeTail_mulVec_of_lt p α hα h₀ e (by omega)]
  simp only [complementaryTailKet, tailKet, show Fintype.card I - d = 2 * d + 1 by omega]

omit [Fintype R] [DecidableEq R] in
/-- Every nonzero input to the final compiler has both probes in their codes. -/
theorem tailKet_probeCodes (α : DitWord I p) (h₀ : ∀ i, α i ≠ 0) (u : DitWord I p)
    (ψ : R → ℂ) (x : TailInput R I p) (h : tailKet p α h₀ d u ψ x ≠ 0) :
    (fun i => x.2 (false, i)) ∈ zeroLabelCode α h₀ d ∧
      (fun i => x.2 (true, i)) ∈ reedSolomon α (2 * d + 1) := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let b : DitWord I p := fun i => x.2 (false, i)
  let c : DitWord I p := fun i => x.2 (true, i)
  have hb : b ∈ C := by
    by_contra hn
    have hz : syndromeTarget C b = 0 := ite_eq_right hn
    apply h
    change _ * _ * syndromeTarget C b * _ * _ * _ = 0
    simp [hz]
  have hc : c ∈ D := by
    by_contra hn
    have hz : syndromeTarget D c = 0 := ite_eq_right hn
    apply h
    change _ * _ * _ * syndromeTarget D c * _ * _ = 0
    simp [hz]
  exact ⟨hb, hc⟩

omit [Fintype R] [DecidableEq R] in
theorem tailKet_accepts (α : DitWord I p) (h₀ : ∀ i, α i ≠ 0) (u : DitWord I p)
    (ψ : R → ℂ) (x : TailInput R I p) (h : tailKet p α h₀ d u ψ x ≠ 0) :
    PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) x.2 = 0 := by
  classical
  let b : DitWord I p := fun i => x.2 (false, i)
  let c : DitWord I p := fun i => x.2 (true, i)
  obtain ⟨hb, hc⟩ := tailKet_probeCodes p α h₀ u ψ x h
  have he : PairedReplacement.packProbe p b c = x.2 := by
    funext ⟨i, j⟩
    cases i <;> rfl
  rw [← he]
  exact (PairedReplacement.reject_pack p _ _ b c).mpr
    ⟨PairedProbe.zip b c, ⟨hb, hc⟩, by simp⟩

/-- The output image when the original first block is retained. Both
probe banks, the spare fifth block and all scratch are still present. -/
noncomputable def keepEmbedding (C D : Set (DitWord I p)) : TailInput R I p ↪ TailOutput R I p :=
  (PairedReplacement.prepared p C D).trans (ElementaryReplacement.appendScratch p)

open scoped Classical in
private theorem final_on_supported [Nonempty I] (C D : Set (DitWord I p)) (f : DitWord I p)
    (ψ : TailInput R I p → ℂ)
    (h : ∀ x, ψ x ≠ 0 → PairedReplacement.reject p C D x.2 = 0) :
    ElementaryReplacement.replacementBranch p (TailReference R I p) C D f *ᵥ ψ =
        if f = 0 then Matrix.basisInclusion (keepEmbedding p C D) *ᵥ ψ else 0 := by
  rw [ElementaryReplacement.replacementBranch_eq, PairedReplacement.replacementBranch_eq,
    ← Matrix.mul_assoc, Matrix.basisInclusion_mul_basisInclusion, ← Matrix.mulVec_mulVec]
  have hs (x : TailInput R I p) (hx : ψ x ≠ 0) :
      (fun _ : I => PairedReplacement.reject p C D x.2) = (0 : DitWord I p) := by
    rw [h x hx]
    rfl
  let F := Matrix.diagonal (fun x : TailInput R I p =>
    if (fun _ => PairedReplacement.reject p C D x.2) = f then (1 : ℂ) else 0)
  have hF : F *ᵥ ψ = if f = 0 then ψ else 0 := by
    funext x
    by_cases hx : ψ x = 0
    · by_cases hf : f = 0 <;> simp [F, Matrix.mulVec_diagonal, hx, hf]
    · rw [show (F *ᵥ ψ) x = (if (fun _ => PairedReplacement.reject p C D x.2) = f
          then 1 else 0) * ψ x from Matrix.mulVec_diagonal _ _ _, hs x hx]
      by_cases hf : f = 0 <;> simp [hf, eq_comm]
  change Matrix.basisInclusion _ *ᵥ (F *ᵥ ψ) = _
  rw [hF]
  split_ifs with hf
  · funext y
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ψ x = 0
    · simp [hx]
    · change (if y = ElementaryReplacement.appendScratch p (PairedReplacement.replaced p C D x)
        then (1 : ℂ) else 0) * ψ x =
        (if y = ElementaryReplacement.appendScratch p (PairedReplacement.prepared p C D x)
          then 1 else 0) * ψ x
      rw [FifthAcceptance.replaced_accept p C D x (hs x hx)]
  · exact Matrix.mulVec_zero _

/-- Run the existing elementary replacement after the physical probe
circuit. Both banks of private flags are retained. -/
noncomputable def afterTail (α : DitWord I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (f : DitWord I p)
    (M : Matrix (WithPreBank R I p) R ℂ) : Matrix (TailOutput R I p) R ℂ :=
  ElementaryReplacement.publishedBranch p (TailReference R I p) α h₀ d f *
    M.submatrix (tailLayout p).symm id

/-- Actual factory branch. The optional X word is a physical late
fourth-resource disturbance before the first probe interaction. -/
noncomputable def nativeFactoryBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : DitWord I p) (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (u f : DitWord I p) : Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (nativeBeforeTail p R α hα h₀ e u)

/-- Evaluate the earlier physical circuit in its final compiler layout. -/
theorem nativeTailInput_mulVec_of_lt (α : DitWord I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (u : DitWord I p) (ψ : R → ℂ) :
    ((nativeBeforeTail p R α hα h₀ e u).submatrix (tailLayout p).symm id) *ᵥ ψ =
      complementaryTailKet p α h₀ d u ψ := by
  rw [show (id : R → R) = Equiv.refl R from rfl, Matrix.submatrix_mulVec_equiv]
  change (nativeBeforeTail p R α hα h₀ e u *ᵥ ψ) ∘ (tailLayout p).symm = _
  rw [nativeBeforeTail_mulVec_of_lt p α hα h₀ e hd]
  funext x
  change complementaryTailKet p α h₀ d u ψ (tailLayout p ((tailLayout p).symm x)) = _
  rw [Equiv.apply_symm_apply]

/-- Evaluate the earlier physical circuit in its final compiler layout. -/
theorem nativeTailInput_mulVec (α : DitWord I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u : DitWord I p) (ψ : R → ℂ) :
    ((nativeBeforeTail p R α hα h₀ e u).submatrix (tailLayout p).symm id) *ᵥ ψ =
      tailKet p α h₀ d u ψ := by
  rw [show (id : R → R) = Equiv.refl R from rfl, Matrix.submatrix_mulVec_equiv]
  change (nativeBeforeTail p R α hα h₀ e u *ᵥ ψ) ∘ (tailLayout p).symm = _
  rw [nativeBeforeTail_mulVec p α hα h₀ e hm]
  funext x
  change tailKet p α h₀ d u ψ (tailLayout p ((tailLayout p).symm x)) = _
  rw [Equiv.apply_symm_apply]

/-- The fully wired factory on an arbitrary reference ket. Only the
accepting final flag sector survives, even when the fourth resource has
an arbitrary dit translation and its preliminary flags reject. -/
theorem nativeFactoryBranch_mulVec (α : DitWord I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u f : DitWord I p) (ψ : R → ℂ) :
    nativeFactoryBranch p R α hα h₀ e u f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion
        (keepEmbedding p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))) *ᵥ
          tailKet p α h₀ d u ψ else 0 := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  rw [nativeFactoryBranch, afterTail, ← Matrix.mulVec_mulVec,
    nativeTailInput_mulVec p α hα h₀ e hm,
    ElementaryReplacement.publishedBranch]
  exact final_on_supported p _ _ f _ fun x hx => tailKet_accepts p α h₀ u ψ x hx

/-- Explicit accepting operator on any reference input. -/
noncomputable def keptAmplitude (R : Type) [Fintype R] [DecidableEq R]
    (α : DitWord I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (u : DitWord I p) :
    Matrix (TailOutput R I p) R ℂ :=
  Matrix.basisInclusion
    (keepEmbedding (R := R) p (zeroLabelCode α h₀ d : Set (DitWord I p))
      (reedSolomon α (2 * d + 1) : Set (DitWord I p))) *
      (show Matrix (TailInput R I p) R ℂ from
        fun x r => tailKet p α h₀ d u (Pi.single r 1) x)

theorem nativeFactoryBranch_eq (α : DitWord I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u f : DitWord I p) :
    nativeFactoryBranch p R α hα h₀ e u f =
      if f = 0 then keptAmplitude p R α h₀ d u else 0 := by
  apply Matrix.ext_of_mulVec_single
  intro r
  rw [nativeFactoryBranch_mulVec p α hα h₀ e hm]
  by_cases hf : f = 0
  · rw [ite_eq_left hf, ite_eq_left hf, keptAmplitude,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  · rw [ite_eq_right hf, ite_eq_right hf, Matrix.zero_mulVec]

/-- The full unnormalized branch on any reference matrix, with no
assumption of a pure reference or conditioning on hidden records. -/
theorem nativeFactoryBranch_map (α : DitWord I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u f : DitWord I p) (ρ : Matrix R R ℂ) :
    (KrausFamily.single (nativeFactoryBranch p R α hα h₀ e u f)).map ρ =
      if f = 0 then (KrausFamily.single (keptAmplitude p R α h₀ d u)).map ρ else 0 := by
  rw [nativeFactoryBranch_eq p α hα h₀ e hm]
  by_cases hf : f = 0 <;> simp [hf, KrausFamily.map_single]

end FTQCLean.AharonovBenOr.PreparedFactory
