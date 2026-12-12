/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTeleportLogicalLaw

/-!
# Chains of teleported gates with prepared initial blocks

The capstones of `FTQCLean/FT/HGPSingleShotTeleportLogicalLaw.lean` assume that the data blocks
start as perfect code states. Here the initial blocks are prepared by towers as well
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 5). Tower `Fin.natAdd Nt j` prepares a pair
of blocks, injected at the first time step of round `period * j` (`TeleChain.initRound`), in the
steps before the first gate, on the data locations of the blocks `i₁ j` and `i₂ j`; from then on
the two blocks are extracted in every round like every other block, so the pair waits for the
first gate under noise and error correction (Gottesman `arXiv:1310.2984v3`, Section 7, line 517).
Towers `Fin.castAdd Ni k` prepare the ancilla pairs of the steps, as before.

The output of one run is then not pointwise the ideal output: the error left by a good tower on
an initial block is a state stabilizer, whose halves have zero syndrome but may act as logical
operators. It enters the run as an initial error `e0` (`SingleShotCSS.initErr`) carried by the
blocks, which the frame of `FTQCLean/FT/HGPSingleShotTeleportFrame.lean`
(`SingleShotCSS.TeleFrameGoodDefect`) reads like a carried defect. Its joint logical read-out on
all blocks lies in the logical subspace `W` of the initial state (`SingleShotCSS.prep_defect_mem`),
so on a good run the read-out is the logical run from the ideal logical inputs shifted by that
read-out. The uniform law on `W` is invariant under the shift, and mixing over the noise gives the
law statement. The subspace `W` is a subspace of the read-outs of all blocks together, not a
product over the blocks, so initial pairs may be entangled across their two blocks, as an encoded
Bell pair is.

The initial errors enter through placements in the steps without gates (`TeleChain.off`), not
through a preparation step of the chain. A preparation step would need dead data and
first-ancilla blocks, whose records are syndromes of blocks holding no code state, and has no
ancilla-pair relation for the ideal tape. Since no gate acts before the first gate, the injected
errors of the initial pairs are at the start of the first gate the initial errors of the blocks
(`TeleChain.dataG_initInj`).

## Main definitions

* `SingleShotBlocks.initPl`: the placement of an initial pair at its round;
  `SingleShotBlocks.TeleChain.initRound`: round `period * j` of initial pair `j`.
* `SingleShotCSS.initErr`: the initial errors on the blocks from the errors of the pairs.
* `SingleShotCSS.initTeleErrX`, `SingleShotCSS.initTeleErrZ`: the sector errors of a sample of
  the joint noise with prepared initial blocks.
* `SingleShotCSS.TeleInitGood`: the good event of a sample, for the run of the sample and for
  every extra point of the pairs with halves of zero syndrome.

## Main statements

* `SingleShotCSS.teleChain_frame_init_of_not_fail`: a run whose representatives do not fail is
  correct up to carried defects, with the initial errors of the prepared pairs.
* `SingleShotCSS.TeleTowerBound.teleChain_init`: the probability of leaving the good event
  `TeleInitGood` is at most `ε`, for towers of any preparations fit for a tower
  (`FTQCLean.Tower.OutCirc.IsTowerPrep`). The law statements below take the CSS states
  `cssState` of logical CSS gates and of initial codes.
* `SingleShotBlocks.initBlock_single`, `SingleShotBlocks.initBlock_eq_sum_single`: the initial
  errors are the sum of the initial errors of the single pairs.
* `SingleShotCSS.prep_defect_mem`: the initial errors have zero syndrome and joint read-out in the
  logical subspace.
* `SingleShotCSS.teleOut_eq_logicalRun_of_good`: on a good run the corrected output is the
  logical run from the shifted ideal inputs.
* `SingleShotCSS.TeleTowerBound.tvDist_logical_init_le`: the law of the corrected outputs is
  within `ε` in total variation of the law of the logical run from a uniform logical point.
* `SingleShotCSS.TeleTowerBound.tvDist_born_init_le`: with each final block measured in the `Z`
  or in the `X` basis, the law of the corrected outputs is within `ε` in total variation of the
  Born law of the logical circuit on the logical CSS state, measured in these bases.

**Scope restriction (frame reading; paired initial blocks; zero-error blocks elsewhere; ideal
tape; live blocks; sequential steps):** the statements are about error
vectors and the frame reading of the records, not states. Towers prepare two-block states, so the
initial blocks come in pairs `(i₁ j, i₂ j)` of two distinct blocks. Every other block starts with
zero error, and a block that has been measured or reset, or that does not yet hold a pair, is
treated as a code block with meaningful syndrome records; the physical
circuit gives such blocks no code state. The hypotheses on the ideal tape (`hπ0`, `hπ`, `hpair`)
are assumed here; `SingleShotBlocks.Phys.Spec.tvDist_towerLaw_le`
(`FTQCLean/FT/HGPSingleShotTowerLaw.lean`) discharges them for the tape of the physical
circuit. Only blocks alive at the end are read, and the steps act one after another. See
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset Matrix ConstantOverheadCircuit

namespace SingleShotBlocks

variable {B T : ℕ}

section Init

variable {Ni : ℕ}

/-- **The placement of the initial pair `j`** injected in round `r j`: the qubit `q` of the first
(second) block of the pair sits on the data location of qubit `q` of block `i₁ j` (`i₂ j`) at the
first time step of round `r j`. -/
def initPl {P D : Type*} {S : ℕ} (r : Fin Ni → Fin T) (i₁ i₂ : Fin Ni → Fin B) (j : Fin Ni)
    (o : P ⊕ P) : ExtLoc (Fin B × P) D S T :=
  .inl ((Sum.elim (fun _ => i₁ j) (fun _ => i₂ j) o, Sum.elim id id o), 0, r j)

variable {Q : Type*}

/-- **The initial errors of the blocks**: block `i` holds the first half `f₁ j` of every pair
`j` with `i₁ j = i` and the second half `f₂ j` of every pair with `i₂ j = i`. -/
def initBlock (i₁ i₂ : Fin Ni → Fin B) {V : Type*} [AddCommMonoid V] (f₁ f₂ : Fin Ni → V)
    (i : Fin B) : V :=
  ∑ j, ((if i₁ j = i then f₁ j else 0) + (if i₂ j = i then f₂ j else 0))

/-- **The initial errors of one pair**: when only pair `j` carries errors, block `i` holds the
first half when `i = i₁ j` and the second half when `i = i₂ j`. -/
theorem initBlock_single (i₁ i₂ : Fin Ni → Fin B) {V : Type*} [AddCommMonoid V] (j : Fin Ni)
    (a b : V) (i : Fin B) :
    initBlock i₁ i₂ (Pi.single j a) (Pi.single j b) i =
      (if i₁ j = i then a else 0) + (if i₂ j = i then b else 0) := by
  rw [initBlock, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · intro j' _ hj
    rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, ite_self, ite_self, add_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- With distinct initial blocks, the first block of pair `j` holds the first half of pair `j`. -/
theorem initBlock_left {i₁ i₂ : Fin Ni → Fin B} (hinj : Function.Injective (Sum.elim i₁ i₂))
    {V : Type*} [AddCommMonoid V] (f₁ f₂ : Fin Ni → V) (j : Fin Ni) :
    initBlock i₁ i₂ f₁ f₂ (i₁ j) = f₁ j := by
  rw [initBlock, Finset.sum_eq_single j]
  · have h : i₂ j ≠ i₁ j := fun h => Sum.inr_ne_inl (hinj (a₁ := .inr j) (a₂ := .inl j) h)
    simp [h]
  · intro j' _ hj
    have h1 : i₁ j' ≠ i₁ j := fun h =>
      hj (Sum.inl_injective (hinj (a₁ := .inl j') (a₂ := .inl j) h))
    have h2 : i₂ j' ≠ i₁ j := fun h => Sum.inr_ne_inl (hinj (a₁ := .inr j') (a₂ := .inl j) h)
    simp [h1, h2]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- With distinct initial blocks, the second block of pair `j` holds the second half of pair
`j`. -/
theorem initBlock_right {i₁ i₂ : Fin Ni → Fin B} (hinj : Function.Injective (Sum.elim i₁ i₂))
    {V : Type*} [AddCommMonoid V] (f₁ f₂ : Fin Ni → V) (j : Fin Ni) :
    initBlock i₁ i₂ f₁ f₂ (i₂ j) = f₂ j := by
  rw [initBlock, Finset.sum_eq_single j]
  · have h : i₁ j ≠ i₂ j := fun h => Sum.inl_ne_inr (hinj (a₁ := .inl j) (a₂ := .inr j) h)
    simp [h]
  · intro j' _ hj
    have h1 : i₁ j' ≠ i₂ j := fun h => Sum.inl_ne_inr (hinj (a₁ := .inl j') (a₂ := .inr j) h)
    have h2 : i₂ j' ≠ i₂ j := fun h =>
      hj (Sum.inr_injective (hinj (a₁ := .inr j') (a₂ := .inr j) h))
    simp [h1, h2]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- A block holding no half of an initial pair holds nothing. -/
theorem initBlock_of_forall_ne {i₁ i₂ : Fin Ni → Fin B} {V : Type*} [AddCommMonoid V]
    (f₁ f₂ : Fin Ni → V) {i : Fin B} (h : ∀ j, i₁ j ≠ i ∧ i₂ j ≠ i) : initBlock i₁ i₂ f₁ f₂ i = 0 :=
  Finset.sum_eq_zero fun j _ => by simp [(h j).1, (h j).2]

/-- **The initial errors are the sum of the initial errors of the single pairs.** -/
theorem initBlock_eq_sum_single (i₁ i₂ : Fin Ni → Fin B) {V : Type*} [AddCommMonoid V]
    (f₁ f₂ : Fin Ni → V) (i : Fin B) :
    initBlock i₁ i₂ f₁ f₂ i = ∑ j, initBlock i₁ i₂ (Pi.single j (f₁ j)) (Pi.single j (f₂ j)) i := by
  simp only [initBlock_single]
  rfl

theorem initBlock_apply (i₁ i₂ : Fin Ni → Fin B) {X V : Type*} [AddCommMonoid V]
    (f₁ f₂ : Fin Ni → X → V) (i : Fin B) (x : X) :
    initBlock i₁ i₂ f₁ f₂ i x = initBlock i₁ i₂ (fun j => f₁ j x) (fun j => f₂ j x) i := by
  simp only [initBlock, Finset.sum_apply, Pi.add_apply, apply_ite (fun f : X → V => f x),
    Pi.zero_apply]

/-- The initial errors are additive in the errors of the pairs. -/
theorem initBlock_add (i₁ i₂ : Fin Ni → Fin B) {V : Type*} [AddCommMonoid V]
    (f₁ f₂ g₁ g₂ : Fin Ni → V) (i : Fin B) :
    initBlock i₁ i₂ (f₁ + g₁) (f₂ + g₂) i = initBlock i₁ i₂ f₁ f₂ i + initBlock i₁ i₂ g₁ g₂ i := by
  simp only [initBlock, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [add_add_add_comm]

variable [Fintype Q] [DecidableEq Q]

/-- **The flips injected by the initial pairs** `g j` along `initPl`. -/
def initInj {κ : Type*} [DecidableEq κ] {S : ℕ} (r : Fin Ni → Fin T) (i₁ i₂ : Fin Ni → Fin B)
    (g : Fin Ni → Q ⊕ Q → F2) :
    ExtLoc (Fin B × Q) (Fin B × κ) S T → F2 :=
  ∑ j, fun e => ∑ o with initPl r i₁ i₂ j o = e, g j o

theorem initInj_inl {κ : Type*} [DecidableEq κ] {S : ℕ} (r : Fin Ni → Fin T)
    (i₁ i₂ : Fin Ni → Fin B) (g : Fin Ni → Q ⊕ Q → F2) (i : Fin B) (q : Q) (k : Fin (S + 1))
    (t : Fin T) :
    initInj (κ := κ) r i₁ i₂ g (.inl ((i, q), k, t)) =
      if k = 0 then
        initBlock i₁ i₂ (fun j => if r j = t then g j (Sum.inl q) else 0)
          (fun j => if r j = t then g j (Sum.inr q) else 0) i
      else 0 := by
  unfold initInj initBlock
  rw [Finset.sum_apply]
  split_ifs with hk
  · subst hk
    refine sum_congr rfl fun j _ => ?_
    rw [sum_filter, Fintype.sum_sum_type]
    simp only [initPl, Sum.inl.injEq, Prod.mk.injEq, Sum.elim_inl, Sum.elim_inr, id, true_and]
    by_cases hr : r j = t <;> by_cases h1 : i₁ j = i <;> by_cases h2 : i₂ j = i <;>
      simp [hr, h1, h2]
  · refine sum_eq_zero fun j _ => sum_eq_zero fun o ho => ?_
    simp only [mem_filter, initPl, Sum.inl.injEq, Prod.mk.injEq] at ho
    exact absurd ho.2.2.1.symm hk

theorem initInj_inr {κ : Type*} [DecidableEq κ] {S : ℕ} (r : Fin Ni → Fin T)
    (i₁ i₂ : Fin Ni → Fin B) (g : Fin Ni → Q ⊕ Q → F2) (c : (Fin B × κ) × Fin T ⊕ Fin B × Q) :
    initInj (κ := κ) (S := S) r i₁ i₂ g (.inr c) = 0 := by
  unfold initInj
  rw [Finset.sum_apply]
  refine sum_eq_zero fun j _ => sum_eq_zero fun o ho => ?_
  simp [initPl] at ho

theorem roundFlip_initInj {κ : Type*} [DecidableEq κ] {S : ℕ} (r : Fin Ni → Fin T)
    (i₁ i₂ : Fin Ni → Fin B) (g : Fin Ni → Q ⊕ Q → F2) (iq : Fin B × Q) (t : Fin T) :
    roundFlip (initInj (κ := κ) (S := S) r i₁ i₂ g) iq t =
      initBlock i₁ i₂ (fun j => if r j = t then g j (Sum.inl iq.2) else 0)
        (fun j => if r j = t then g j (Sum.inr iq.2) else 0) iq.1 := by
  obtain ⟨i, q⟩ := iq
  unfold roundFlip
  simp only [initInj_inl, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

/-- The initial pairs flip no outcome. -/
theorem bitVec_initInj {κ : Type*} [DecidableEq κ] {S : ℕ} (r : Fin Ni → Fin T)
    (i₁ i₂ : Fin Ni → Fin B) (HX : Matrix (Fin B × κ) (Fin B × Q) F2)
    (τ : Fin B × κ → Fin B × Q → Fin S) (g : Fin Ni → Q ⊕ Q → F2) (c : (Fin B × κ) × Fin T) :
    bitVec HX τ (initInj r i₁ i₂ g) (.inr c) = 0 := by
  simp only [bitVec, initInj_inr, add_zero]
  refine sum_eq_zero fun q _ => ?_
  rw [sum_eq_zero fun k hk => ?_, mul_zero]
  rw [initInj_inl, ite_eq_right_iff]
  intro h
  have := (mem_filter.1 hk).2
  rw [h] at this
  exact absurd this (Nat.not_lt_zero _)

end Init

namespace TeleChain

variable {Nt : ℕ} (C : TeleChain B T Nt)

section Init

variable {Ni : ℕ}

/-- **The round in which the initial pair `j` is injected**: round `period * j`, the start of
step `j` of the `off` steps before the first gate (Gottesman `arXiv:1310.2984v3`, Section 7,
line 517: logical qubits created early wait, under error correction, until they are used). -/
def initRound (hNi : Ni ≤ C.off) (j : Fin Ni) : Fin T :=
  ⟨C.period * j, by
    have := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le j.isLt hNi) C.period_pos
    have := C.start_add_le
    unfold start at this
    omega⟩

theorem initRound_lt_start (hNi : Ni ≤ C.off) (j : Fin Ni) :
    (C.initRound hNi j : ℕ) < C.start :=
  Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le j.isLt hNi) C.period_pos

theorem initRound_injective (hNi : Ni ≤ C.off) : Function.Injective (C.initRound hNi) :=
  fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_left C.period_pos (congrArg Fin.val h))

end Init

section InitSector

variable {Q κ : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq κ] {S Ni : ℕ}
  (hNi : Ni ≤ C.off) (i₁ i₂ : Fin Ni → Fin B)

open SingleShotCirc

private theorem ite_lt_add_ite_eq {V : Type*} [AddMonoid V] (a : V) (x t : ℕ) :
    ((if x < t then a else 0) + if x = t then a else 0) = if x < t + 1 then a else 0 := by
  rcases lt_trichotomy x t with h | rfl | h
  · simp [h, h.ne, Nat.lt_succ_of_lt h]
  · simp
  · simp [h.not_gt, h.ne', show ¬ x < t + 1 by omega]

/-- **Before the first gate the injected data errors of the initial pairs are the errors of the
pairs injected so far**: no gate acts before the first gate. -/
theorem dataG_initInj_of_le_start (rev : Bool) (g : Fin Ni → Q ⊕ Q → F2) :
    ∀ t ≤ C.start, ∀ iq : Fin B × Q,
      dataG (fun s => blin (C.mat rev s)) (initInj (κ := κ) (S := S) (C.initRound hNi) i₁ i₂ g) t
        iq = initBlock i₁ i₂ (fun j => if (C.initRound hNi j : ℕ) < t then g j (.inl iq.2) else 0)
          (fun j => if (C.initRound hNi j : ℕ) < t then g j (.inr iq.2) else 0) iq.1 := by
  intro t
  induction t with
  | zero => intro _ iq; simp [dataG, initBlock]
  | succ t ih =>
    intro ht iq
    have hT := C.start_add_le
    have h : t < T := by omega
    rw [dataG_succ _ _ ⟨t, h⟩, C.mat_of_lt_start rev (show t < C.start by omega),
      blin_resetSetMat_empty]
    simp only [Pi.add_apply]
    rw [ih (by omega), roundFlip_initInj, ← initBlock_add]
    congr 1 <;> funext j <;> simp only [Pi.add_apply, Fin.ext_iff, ite_lt_add_ite_eq]

/-- **The injected data errors of the initial pairs are the initial errors moved by the chain**,
from the first gate on. -/
theorem dataG_initInj (rev : Bool) (g : Fin Ni → Q ⊕ Q → F2) :
    ∀ t ≤ T, C.start ≤ t → dataG (fun s => blin (C.mat rev s))
      (initInj (κ := κ) (S := S) (C.initRound hNi) i₁ i₂ g) t =
      C.injRun rev (initBlock i₁ i₂ (fun j q => g j (.inl q)) (fun j q => g j (.inr q))) 0 0 t := by
  have hstart : ∀ iq : Fin B × Q, dataG (fun s => blin (C.mat rev s))
      (initInj (κ := κ) (S := S) (C.initRound hNi) i₁ i₂ g) C.start iq =
      C.injRun rev (initBlock i₁ i₂ (fun j q => g j (.inl q)) (fun j q => g j (.inr q))) 0 0
        C.start iq := by
    intro iq
    rw [C.dataG_initInj_of_le_start hNi i₁ i₂ rev g _ le_rfl iq,
      C.injRun_of_le_start rev _ 0 0 _ le_rfl]
    beta_reduce
    rw [initBlock_apply]
    congr 1 <;> funext j <;> rw [ite_eq_left (C.initRound_lt_start hNi j)]
  intro t
  induction t with
  | zero =>
    intro _ h0
    have h00 : C.start = 0 := by omega
    have := funext hstart
    rwa [h00] at this
  | succ t ih =>
    intro ht hs
    rcases Nat.eq_or_lt_of_le hs with he | hlt
    · rw [← he]
      exact funext hstart
    · have h : t < T := ht
      rw [dataG_succ _ _ ⟨t, h⟩, injRun_succ, C.injSlice_zero, add_zero, ih h.le (by omega)]
      funext iq
      simp only [Pi.add_apply, roundFlip_initInj, add_eq_left, initBlock]
      refine sum_eq_zero fun j _ => ?_
      have := C.initRound_lt_start hNi j
      have hne : C.initRound hNi j ≠ ⟨t, h⟩ := fun e => by
        rw [e] at this
        simp only at this
        omega
      simp [hne]

/-- **One sector of the chain with the initial pairs injected**: if both halves of every initial
pair error have zero syndrome, the decoded outcome of every measurement from the first gate on
moves by the initial errors moved by the chain to the measured block. -/
theorem measDec_add_initInj (Hm : Matrix κ Q F2) (τ : Fin B × κ → Fin B × Q → Fin S)
    (rev : Bool) (decS : (Fin B × κ → F2) → (Fin B × κ → F2) × (Fin B × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2))
    (g : Fin Ni → Q ⊕ Q → F2) (h₁ : ∀ j, Hm *ᵥ (fun q => g j (.inl q)) = 0)
    (h₂ : ∀ j, Hm *ᵥ (fun q => g j (.inr q)) = 0) (m : Fin (T + 1) × Fin B)
    (hm0 : C.start ≤ m.1.val)
    (x : ExtLoc (Fin B × Q) (Fin B × κ) S T → F2) (r : RLoc (Fin B) Q T → F2) :
    measDec Hm τ (fun s => blin (C.mat rev s)) decS decS₁ m
        (x + initInj (C.initRound hNi) i₁ i₂ g) r =
      measDec Hm τ (fun s => blin (C.mat rev s)) decS decS₁ m x r +
        fun q => C.injRun rev (initBlock i₁ i₂ (fun j q => g j (.inl q))
          (fun j q => g j (.inr q))) 0 0 m.1 (m.2, q) := by
  have hslice : ∀ (f₁ f₂ : Fin Ni → Q → F2), (∀ j, Hm *ᵥ f₁ j = 0) → (∀ j, Hm *ᵥ f₂ j = 0) →
      (fun iq : Fin B × Q => initBlock i₁ i₂ f₁ f₂ iq.1 iq.2) ∈ bker (Fin B) Hm := by
    intro f₁ f₂ hf₁ hf₂
    rw [mem_bker]
    funext ⟨i, c⟩
    rw [mulVec_bdiag]
    have e : blk (fun iq : Fin B × Q => initBlock i₁ i₂ f₁ f₂ iq.1 iq.2) i =
        initBlock i₁ i₂ f₁ f₂ i := rfl
    rw [e, initBlock, mulVec_sum]
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine sum_eq_zero fun j _ => ?_
    split_ifs <;> simp [mulVec_add, hf₁, hf₂]
  have hround : ∀ t : Fin T, (fun iq => roundFlip (initInj (κ := κ) (S := S) (C.initRound hNi)
      i₁ i₂ g) iq t) ∈ bker (Fin B) Hm := by
    intro t
    have e : (fun iq => roundFlip (initInj (κ := κ) (S := S) (C.initRound hNi) i₁ i₂ g) iq t) =
        fun iq : Fin B × Q => initBlock i₁ i₂
          (fun j q => if C.initRound hNi j = t then g j (.inl q) else 0)
          (fun j q => if C.initRound hNi j = t then g j (.inr q) else 0) iq.1 iq.2 := by
      funext iq
      rw [roundFlip_initInj, initBlock_apply]
    rw [e]
    refine hslice _ _ (fun j => ?_) (fun j => ?_) <;> split_ifs
    · exact h₁ j
    · exact mulVec_zero _
    · exact h₂ j
    · exact mulVec_zero _
  have hd : ∀ t, dataG (fun s => blin (C.mat rev s))
      (initInj (κ := κ) (S := S) (C.initRound hNi) i₁ i₂ g) t ∈ bker (Fin B) Hm := by
    intro t
    induction t with
    | zero => exact (bker (Fin B) Hm).zero_mem
    | succ t ih =>
      by_cases h : t < T
      · rw [dataG_succ _ _ ⟨t, h⟩]
        exact (bker (Fin B) Hm).add_mem (blin_mem_bker _ ih) (hround ⟨t, h⟩)
      · simp only [dataG, h, dite_false]
        exact ih
  have hm1 : m.1.val ≤ T := Nat.lt_succ_iff.mp m.1.isLt
  have hm : Hm *ᵥ blk (dataG (fun s => blin (C.mat rev s))
      (initInj (κ := κ) (S := S) (C.initRound hNi) i₁ i₂ g) m.1) m.2 = 0 := by
    funext c
    have := congrFun (mem_bker.1 (hd m.1)) (m.2, c)
    rwa [mulVec_bdiag] at this
  rw [measDec_add_of Hm τ _ (fun t u v => blin_add _ u v) decS decS₁ m x _ r
    (fun t => mem_bker.1 (hd _)) (bitVec_initInj _ i₁ i₂ _ τ g) hm,
    C.dataG_initInj hNi i₁ i₂ rev g _ hm1 hm0]
  rfl

end InitSector

section Shift

variable {V : Type*} [AddCommGroup V] [Module F2 V]

private theorem f2_add_self₃ (v : V) : v + v = 0 := by
  rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]

variable (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
  (hadd : ∀ e F G, lk e (F + G) = lk e F + lk e G)
include hadd

/-- **The frame is additive in the records**: the frame kept from records `d + e` is the frame
kept from `d` plus the frame kept from `e` starting from zero, when the links act additively. -/
theorem frameRun_add (Γ : Fin Nt → V →ₗ[F2] V) (F0 : Fin B → V) (d e : Fin Nt → V) :
    ∀ n i, C.frameRun lk Γ F0 (d + e) n i =
      C.frameRun lk Γ F0 d n i + C.frameRun lk Γ 0 e n i := by
  intro n i
  have := C.blockRun_add lk lk lk hadd F0 0 (fun k F => Γ k ((d + e) k + F (C.gate k).data))
    (fun k F => Γ k (d k + F (C.gate k).data)) (fun k F => Γ k (e k + F (C.gate k).data))
    (fun k F G => by
      simp only [Pi.add_apply, ← map_add]
      congr 1
      abel) n i
  rw [add_zero] at this
  exact this

/-- **The frame of the initial errors**: the frame kept from the records of the carried initial
errors `W = blockRun lk e0 0` is `W` plus the frame image `blockRun lk e0 (fun k F => Γ k (F data))`
of the initial errors, when the links act additively. -/
theorem frameRun_zero_blockRun (Γ : Fin Nt → V →ₗ[F2] V) (e0 : Fin B → V) :
    ∀ n i, C.frameRun lk Γ 0 (fun k => C.blockRun lk e0 (fun _ _ => 0) k (C.gate k).data) n i =
      C.blockRun lk e0 (fun _ _ => 0) n i +
        C.blockRun lk e0 (fun k F => Γ k (F (C.gate k).data)) n i := by
  intro n
  induction n with
  | zero => intro i; simp [frameRun, blockRun, f2_add_self₃]
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · simp only [frameRun] at ih ⊢
      rw [blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn,
        ← Pi.add_apply (C.linkApply lk _ _), ← C.linkApply_add lk hadd]
      refine congrArg (fun F => C.linkApply lk ⟨n, hn⟩ F i) (funext fun i => ?_)
      simp only [Pi.add_apply]
      split_ifs
      · rw [ih, ← add_assoc, f2_add_self₃, zero_add, zero_add]
      · rw [add_zero]
      · exact ih i
    · simp only [frameRun, blockRun, hn, dite_false] at ih ⊢
      exact ih i

end Shift

/-- **The placements of the ancilla pairs and of the initial pairs are injective**: the initial
pairs are injected in distinct rounds before the first gate, each on two distinct blocks. -/
theorem append_pl_initPl_injective {P D : Type*} {S Ni : ℕ} (hNi : Ni ≤ C.off)
    (i₁ i₂ : Fin Ni → Fin B) (hne : ∀ j, i₁ j ≠ i₂ j) :
    Function.Injective fun ko : Σ _ : Fin (Nt + Ni), P ⊕ P =>
      (Fin.append (fun k => C.pl (D := D) (S := S) k)
        (fun j => initPl (C.initRound hNi) i₁ i₂ j) ko.1 ko.2 : ExtLoc (Fin B × P) D S T) := by
  have hcross : ∀ (i : Fin Nt) (j : Fin Ni) (o o' : P ⊕ P),
      C.pl (D := D) (S := S) i o ≠ initPl (C.initRound hNi) i₁ i₂ j o' := by
    intro i j o o' h
    simp only [pl, initPl, Sum.inl.injEq, Prod.mk.injEq] at h
    have h1 := congrArg Fin.val h.2.2
    have h2 := C.initRound_lt_start hNi j
    simp only [round] at h1
    omega
  rintro ⟨k, o⟩ ⟨k', o'⟩ h
  simp only at h
  induction k using Fin.addCases with
  | left i =>
    induction k' using Fin.addCases with
    | left i' =>
      simp only [Fin.append_left] at h
      have := C.pl_injective (P := P) (D := D) (S := S) (a₁ := ⟨i, o⟩) (a₂ := ⟨i', o'⟩) h
      obtain ⟨rfl, ho⟩ := Sigma.mk.inj_iff.1 this
      rw [eq_of_heq ho]
    | right j' =>
      simp only [Fin.append_left, Fin.append_right] at h
      exact absurd h (hcross i j' o o')
  | right j =>
    induction k' using Fin.addCases with
    | left i' =>
      simp only [Fin.append_left, Fin.append_right] at h
      exact absurd h.symm (hcross i' j o' o)
    | right j' =>
      simp only [Fin.append_right, initPl, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hb, hq⟩, -, hr⟩ := h
      obtain rfl := C.initRound_injective hNi hr
      rcases o with q | q <;> rcases o' with q' | q' <;>
        simp only [Sum.elim_inl, Sum.elim_inr, id] at hb hq
      · rw [hq]
      · exact absurd hb (hne j)
      · exact absurd hb.symm (hne j)
      · rw [hq]

end TeleChain

end SingleShotBlocks

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {S T B Nt Ni : ℕ}

private theorem f2_shift {V : Type*} [AddCommGroup V] [Module F2 V] (a b c d w v : V) :
    a + (w + v) + b + (c + w) + (d + v) = a + b + c + d := by
  have hw : w + w = 0 := by rw [← two_smul F2 w, show (2 : F2) = 0 from rfl, zero_smul]
  have hv : v + v = 0 := by rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]
  calc _ = a + b + c + d + (w + w) + (v + v) := by abel
    _ = _ := by rw [hw, hv, add_zero, add_zero]

private theorem f2_shift₂ {V : Type*} [AddCommGroup V] [Module F2 V] (a b c d w v : V) :
    a + w + (b + (w + v)) + c + (d + v) = a + b + c + d := by
  have hw : w + w = 0 := by rw [← two_smul F2 w, show (2 : F2) = 0 from rfl, zero_smul]
  have hv : v + v = 0 := by rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]
  calc _ = a + b + c + d + (w + w) + (v + v) := by abel
    _ = _ := by rw [hw, hv, add_zero, add_zero]

/-- **The initial errors of the blocks from the initial pairs** `s0 j`: block `i₁ j` holds the
first half and block `i₂ j` the second half of `s0 j`. -/
def initErr (i₁ i₂ : Fin Ni → Fin B) (s0 : Fin Ni → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :
    Fin B → Symp (Qb κ ι) F2 :=
  initBlock i₁ i₂ (fun j => fstBlock (s0 j)) (fun j => sndBlock (s0 j))

/-- **Records moved by initial errors move the correctness up to carried defects**: if a run is
correct up to carried defects with no initial errors, and the decoded records of a second run
are those of the first plus the initial errors `e0` carried along the chain
(`blockRun e0 0`, nothing written on the output blocks), then the second run is correct up to
carried defects with initial errors `e0`. -/
theorem TeleFrameGoodDefect.of_shift {H : Matrix κ ι F2} {C : TeleChain B T Nt}
    {fin : Finset (Fin (T + 1) × Fin B)}
    {τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S}
    {τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S}
    {decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)}
    {decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)}
    {Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2}
    {a a' : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T} {b b' : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T}
    {p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2}
    (h : TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ a b p 0) (e0 : Fin B → Symp (Qb κ ι) F2)
    (hrec : ∀ k, sympMeasDec H C τX τZ decS decS₁ a' b' (C.measTime k, (C.gate k).anc₁)
        (C.measTime k, (C.gate k).data) =
      sympMeasDec H C τX τZ decS decS₁ a b (C.measTime k, (C.gate k).anc₁)
        (C.measTime k, (C.gate k).data) +
        C.blockRun TeleChain.linkSymp e0 (fun _ _ => 0) k (C.gate k).data)
    (hfin : ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1 → sympMeasDec H C τX τZ decS decS₁ a' b' m m =
      sympMeasDec H C τX τZ decS decS₁ a b m m +
        C.blockRun TeleChain.linkSymp e0 (fun _ _ => 0) Nt m.2) :
    TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ a' b' p e0 := by
  intro c F0
  obtain ⟨h1, h2⟩ := h c F0
  have hd : (c + fun k => sympMeasDec H C τX τZ decS decS₁ a' b' (C.measTime k, (C.gate k).anc₁)
      (C.measTime k, (C.gate k).data)) =
      (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b (C.measTime k, (C.gate k).anc₁)
        (C.measTime k, (C.gate k).data)) +
        fun k : Fin Nt => C.blockRun TeleChain.linkSymp e0 (fun _ _ => 0) k (C.gate k).data := by
    funext k
    simp only [Pi.add_apply, hrec]
    abel
  have hF : ∀ n i, C.frameRun TeleChain.linkSymp Γ F0
      (c + fun k => sympMeasDec H C τX τZ decS decS₁ a' b'
      (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) n i =
      C.frameRun TeleChain.linkSymp Γ F0 (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) n i +
      C.frameRun TeleChain.linkSymp Γ 0
        (fun k => C.blockRun TeleChain.linkSymp e0 (fun _ _ => 0) k (C.gate k).data) n i := by
    rw [hd]
    exact C.frameRun_add TeleChain.linkSymp TeleChain.linkSymp_add Γ F0 _ _
  have hP : ∀ n i, C.blockRun TeleChain.linkSymp e0 (fun k _ => sndBlock (p k)) n i =
      C.blockRun TeleChain.linkSymp 0 (fun k _ => sndBlock (p k)) n i +
        C.blockRun TeleChain.linkSymp e0 (fun _ _ => 0) n i := by
    intro n i
    have := C.blockRun_add _ _ _ TeleChain.linkSymp_add 0 e0 (fun k _ => sndBlock (p k))
      (fun k _ => sndBlock (p k)) (fun _ _ => 0) (fun _ _ _ => (add_zero _).symm) n i
    rwa [zero_add] at this
  have hD : ∀ n i, C.blockRun TeleChain.linkSymp e0
      (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) + Γ k (F (C.gate k).data)) n i =
      C.blockRun TeleChain.linkSymp 0 (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) +
        Γ k (F (C.gate k).data)) n i +
      C.blockRun TeleChain.linkSymp e0 (fun k F => Γ k (F (C.gate k).data)) n i := by
    intro n i
    have := C.blockRun_add _ _ _ TeleChain.linkSymp_add 0 e0
      (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) + Γ k (F (C.gate k).data))
      (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) + Γ k (F (C.gate k).data))
      (fun k F => Γ k (F (C.gate k).data)) (fun k F G => by
      simp only [Pi.add_apply, map_add]
      abel) n i
    rwa [zero_add] at this
  have hZ := C.frameRun_zero_blockRun TeleChain.linkSymp TeleChain.linkSymp_add Γ e0
  refine ⟨fun n i => ?_, fun m hm hT => ?_⟩
  · rw [hF, hP, hD, hZ]
    convert h1 n i using 1
    exact f2_shift _ _ _ _ _ _
  · rw [hfin m hm hT, hF, hD, hZ]
    convert h2 m hm hT using 1
    exact f2_shift₂ _ _ _ _ _ _

/-- **The decoded records move by the carried initial errors.** Inject the initial pair `s0 j`
(both halves of zero syndrome) on the blocks `i₁ j`, `i₂ j` at the start of round `period * j`,
before the first gate. Then the decoded Bell record of step `k` moves by the initial errors
carried to its data block, and every final read-out after the last step by the initial errors
carried to its block. -/
theorem sympMeasDec_add_initInj (H : Matrix κ ι F2) (C : TeleChain B T Nt) (hNi : Ni ≤ C.off)
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) (i₁ i₂ : Fin Ni → Fin B)
    (s0 : Fin Ni → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hs0 : ∀ j, hgpSympCheck H *ᵥ fstBlock (s0 j) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (s0 j) = 0)
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) :
    (∀ k, sympMeasDec H C τX τZ decS decS₁
        (a.1 + ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j) (s0 j), a.2)
        (b.1 + ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j) (s0 j), b.2)
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data) =
      sympMeasDec H C τX τZ decS decS₁ a b (C.measTime k, (C.gate k).anc₁)
        (C.measTime k, (C.gate k).data) +
        C.blockRun TeleChain.linkSymp (initErr i₁ i₂ s0) (fun _ _ => 0) k (C.gate k).data) ∧
    ∀ m : Fin (T + 1) × Fin B, C.start + C.period * Nt ≤ m.1 → sympMeasDec H C τX τZ decS decS₁
        (a.1 + ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j) (s0 j), a.2)
        (b.1 + ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j) (s0 j), b.2) m m =
      sympMeasDec H C τX τZ decS decS₁ a b m m +
        C.blockRun TeleChain.linkSymp (initErr i₁ i₂ s0) (fun _ _ => 0) Nt m.2 := by
  have eX : initBlock i₁ i₂ (fun j q => s0 j (xCoord (Sum.inl q)))
      (fun j q => s0 j (xCoord (Sum.inr q))) = fun i q => initErr i₁ i₂ s0 i (Sum.inl q) := by
    funext i q
    rw [initErr, initBlock_apply, initBlock_apply]
    rfl
  have eZ : initBlock i₁ i₂ (fun j q => s0 j (zCoord (Sum.inl q)))
      (fun j q => s0 j (zCoord (Sum.inr q))) = fun i q => initErr i₁ i₂ s0 i (Sum.inr q) := by
    funext i q
    rw [initErr, initBlock_apply, initBlock_apply]
    rfl
  have hX : ∀ m : Fin (T + 1) × Fin B, C.start ≤ m.1.val →
      measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS decS₁ m
        (a.1 + ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j) (s0 j)) a.2 =
      measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS decS₁ m a.1 a.2 +
        fun q => C.injRun false (fun i q => initErr i₁ i₂ s0 i (Sum.inl q)) 0 0 m.1 (m.2, q) :=
    fun m hm => by
      rw [← eX]
      exact C.measDec_add_initInj hNi i₁ i₂ (hgpHX H H) τX false decS decS₁
        (fun j o => s0 j (xCoord o)) (fun j => hgpHX_mulVec_x_of_hgpSympCheck (hs0 j).1)
        (fun j => hgpHX_mulVec_x_of_hgpSympCheck (hs0 j).2) m hm a.1 a.2
  have hLZ : (fun s => blin (C.mat false s)ᵀ : ℕ → (Fin B × Qb κ ι → F2) → Fin B × Qb κ ι → F2) =
      fun s => blin (C.mat true s) := funext fun s => by rw [C.mat_transpose]
  have hZ : ∀ m : Fin (T + 1) × Fin B, C.start ≤ m.1.val →
      measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s)) (zDecS decS) (zDecS₁ decS₁) m
        (b.1 + ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j) (s0 j)) b.2 =
      measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s)) (zDecS decS) (zDecS₁ decS₁) m
        b.1 b.2 +
        fun q => C.injRun true (fun i q => initErr i₁ i₂ s0 i (Sum.inr q)) 0 0 m.1 (m.2, q) :=
    fun m hm => by
      rw [← eZ]
      exact C.measDec_add_initInj hNi i₁ i₂ (hgpHZ H H) τZ true (zDecS decS) (zDecS₁ decS₁)
        (fun j o => s0 j (zCoord o)) (fun j => hgpHZ_mulVec_z_of_hgpSympCheck (hs0 j).1)
        (fun j => hgpHZ_mulVec_z_of_hgpSympCheck (hs0 j).2) m hm b.1 b.2
  have cX : ∀ n i q, C.blockRun (TeleChain.linkAdd false)
      (fun i q => initErr i₁ i₂ s0 i (Sum.inl q)) (fun _ _ => 0) n i q =
      C.blockRun TeleChain.linkSymp (initErr i₁ i₂ s0) (fun _ _ => 0) n i (Sum.inl q) :=
    fun n i q => (congrFun (C.blockRun_map (fun v : Symp (Qb κ ι) F2 => fun q => v (Sum.inl q))
      rfl TeleChain.linkSymp (TeleChain.linkAdd false) (fun _ _ _ => rfl)
      (initErr i₁ i₂ s0) (fun _ => 0) n i) q).symm
  have cZ : ∀ n i q, C.blockRun (TeleChain.linkAdd true)
      (fun i q => initErr i₁ i₂ s0 i (Sum.inr q)) (fun _ _ => 0) n i q =
      C.blockRun TeleChain.linkSymp (initErr i₁ i₂ s0) (fun _ _ => 0) n i (Sum.inr q) :=
    fun n i q => (congrFun (C.blockRun_map (fun v : Symp (Qb κ ι) F2 => fun q => v (Sum.inr q))
      rfl TeleChain.linkSymp (TeleChain.linkAdd true) (fun _ _ _ => rfl)
      (initErr i₁ i₂ s0) (fun _ => 0) n i) q).symm
  have hmeas : ∀ k : Fin Nt, C.start ≤ (C.measTime k).val := fun k => by
    simp only [TeleChain.measTime]
    omega
  refine ⟨fun k => ?_, fun m hT' => ?_⟩
  · funext c
    rcases c with q | q
    · rw [Pi.add_apply, sympMeasDec, sympMeasDec, Sum.elim_inl, Sum.elim_inl, hX _ (hmeas k),
        Pi.add_apply, ← cX]
      exact congrArg _ ((C.injRun_measTime_tgt false _ 0 0 k q).trans (add_zero _))
    · rw [Pi.add_apply, sympMeasDec, sympMeasDec, Sum.elim_inr, Sum.elim_inr, hZ _ (hmeas k),
        Pi.add_apply, ← cZ]
      exact congrArg _ ((C.injRun_measTime_tgt true _ 0 0 k q).trans (add_zero _))
  · have hm : C.start ≤ m.1.val := by omega
    funext c
    rcases c with q | q
    · rw [Pi.add_apply, sympMeasDec, sympMeasDec, Sum.elim_inl, Sum.elim_inl, hX _ hm,
        Pi.add_apply, ← cX]
      exact congrArg _ (C.injRun_of_le false _ 0 0 _ hT' _ q)
    · rw [Pi.add_apply, sympMeasDec, sympMeasDec, Sum.elim_inr, Sum.elim_inr, hZ _ hm,
        Pi.add_apply, ← cZ]
      exact congrArg _ (C.injRun_of_le true _ 0 0 _ hT' _ q)

/-- **Frame-level correctness of one run of a chain with prepared initial blocks, up to carried
defects** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 5). As in
`teleChain_frame_defect_of_not_fail`, and moreover initial pairs `A0 j` are injected at the
start of round `period * j`, before the first gate, on the blocks `i₁ j`, `i₂ j`; they differ
from their representatives `R0 j` by elements of subspaces `Sp0 j` both halves of whose elements
have zero syndrome. If the block circuit with all representatives injected
does not fail, the run with the pair errors injected is correct up to carried defects with
initial errors `initErr i₁ i₂ (A0 + R0)`. -/
theorem teleChain_frame_init_of_not_fail (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (hNi : Ni ≤ C.off) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (i₁ i₂ : Fin Ni → Fin B)
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (xX : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T → F2)
    (rX : RLoc (Fin B) (Qb κ ι) T → F2)
    (xZ : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T → F2)
    (rZ : RLoc (Fin B) (Qb κ ι) T → F2)
    (A R : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) (hAR : ∀ k, A k + R k ∈ Sp k)
    (A0 R0 : Fin Ni → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hAR0 : ∀ j, A0 j + R0 j ∈ Sp0 j)
    (hfail : ¬ BlockCircFail H τX τZ (C.mat false) (C.meas ∪ fin) decS decS₁
      (xX + ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjX (C.pl j) (R j), rX)
      (xZ + ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjZ (C.pl j) (R j), rZ)) :
    TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ
      (xX + ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j) (A0 j) +
        ∑ j, pairInjX (C.pl j) (A j), rX)
      (xZ + ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j) (A0 j) +
        ∑ j, pairInjZ (C.pl j) (A j), rZ)
      (fun j => A j + R j) (initErr i₁ i₂ fun j => A0 j + R0 j) := by
  have h0 := teleChain_frame_defect_of_not_fail H C fin τX τZ decS decS₁ Γ hΓS Sp hSp _ rX _ rZ
    A R hAR hfail
  obtain ⟨hrec, hfin⟩ := sympMeasDec_add_initInj H C hNi τX τZ decS decS₁ i₁ i₂
    (fun j => A0 j + R0 j) (fun j => hSp0 j _ (hAR0 j))
    (xX + ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjX (C.pl j) (A j), rX)
    (xZ + ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjZ (C.pl j) (A j), rZ)
  have eX : xX + ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j) (A0 j) +
      ∑ j, pairInjX (C.pl j) (A j) =
      xX + ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjX (C.pl j) (A j) +
      ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j) (A0 j + R0 j) := by
    rw [sum_pairInjX_eq_add _ A0 R0]
    abel
  have eZ : xZ + ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j) (A0 j) +
      ∑ j, pairInjZ (C.pl j) (A j) =
      xZ + ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjZ (C.pl j) (A j) +
      ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j) (A0 j + R0 j) := by
    rw [sum_pairInjZ_eq_add _ A0 R0]
    abel
  rw [eX, eZ]
  exact h0.of_shift _ hrec fun m _ hm => hfin m hm

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The good event of a run with prepared initial blocks** (Gottesman `arXiv:1310.2984v3`,
Theorem 1 and Section 5), on a sample `ω` of the joint noise of the towers `X` at levels `n` and
the engine: every tower leaves an error in its pair subspace modulo its region (`Sp k` for the
ancilla pairs, `Sp0 j` for the initial pairs), and for every extra point `y` of the pairs whose
halves have zero syndrome, the run with the tower errors plus `y` injected on the pairs is correct
up to carried defects, with pair errors and initial errors the tower errors plus `y` plus their
representatives. With `y = 0` this is the run of the sample. -/
def TeleInitGood (H : Matrix κ ι F2) (C : TeleChain B T Nt) (hNi : Ni ≤ C.off)
    (fin : Finset (Fin (T + 1) × Fin B)) (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {Λ : Type} [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T)) {Out : Type}
    (X : Fin (Nt + Ni) → OutCirc Out (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (i₁ i₂ : Fin Ni → Fin B)
    (ω : JointSampleOf (steaneTowers X n) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)) :
    Prop :=
  (∀ k, towerAnc X n ω k + supportedRep (Fin.append Sp Sp0 k) (towerAnc X n ω k)
      (pairRegion (towerReg X n ω k)) ∈ Fin.append Sp Sp0 k) ∧
    ∀ y : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2,
      (∀ c, hgpSympCheck H *ᵥ fstBlock (y c) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (y c) = 0) →
      TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ
        (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 +
            ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j)
              (towerAnc X n ω (Fin.natAdd Nt j) + y (Fin.natAdd Nt j)) +
            ∑ k, pairInjX (C.pl k) (towerAnc X n ω (Fin.castAdd Ni k) + y (Fin.castAdd Ni k)),
          readFlip ω.1.1.toLeft ω.1.2.1.1.2)
        (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 +
            ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j)
              (towerAnc X n ω (Fin.natAdd Nt j) + y (Fin.natAdd Nt j)) +
            ∑ k, pairInjZ (C.pl k) (towerAnc X n ω (Fin.castAdd Ni k) + y (Fin.castAdd Ni k)),
          readFlip ω.1.1.toLeft ω.1.2.1.2.2)
        (fun k => towerAnc X n ω (Fin.castAdd Ni k) + y (Fin.castAdd Ni k) +
          supportedRep (Sp k) (towerAnc X n ω (Fin.castAdd Ni k))
            (pairRegion (towerReg X n ω (Fin.castAdd Ni k))))
        (initErr i₁ i₂ fun j => towerAnc X n ω (Fin.natAdd Nt j) + y (Fin.natAdd Nt j) +
          supportedRep (Sp0 j) (towerAnc X n ω (Fin.natAdd Nt j))
            (pairRegion (towerReg X n ω (Fin.natAdd Nt j))))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The probability that a run with prepared initial blocks is not correct up to carried
defects** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 5). From the tower bound with
`Nt + Ni` towers of preparations `X` fit for a tower, the first `Nt` preparing the ancilla pairs
of the steps and the last `Ni` preparing the initial pairs injected at the rounds `period * j`
before the first gate on the blocks `i₁ j`, `i₂ j`: the weight of the samples outside the good
event `TeleInitGood` is at most `ε`. Outside it some tower leaves an error outside its pair
subspace, or for some extra point `y` of the pairs with halves of zero syndrome, the run with
`y` added to the tower errors is not correct up to carried defects, with initial errors
`initErr i₁ i₂` of the errors of the initial pairs. The run of the sample is the case `y = 0`. -/
theorem TeleTowerBound.teleChain_init {H : Matrix κ ι F2} {s K' Vd ℓ : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H S T B s K' Vd ℓ (Nt + Ni) p ε) (hVd : 1 ≤ Vd) (C : TeleChain B T Nt)
    (hNi : Ni ≤ C.off) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (X : Fin (Nt + Ni) → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hX : ∀ k, (X k).IsTowerPrep)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (h0 : ∀ k, ∀ v : Symp (X (Fin.castAdd Ni k)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.castAdd Ni k)).out
        ((X (Fin.castAdd Ni k)).circ.frag.outFrame v 0)) ∈ Sp k)
    (i₁ i₂ : Fin Ni → Fin B)
    (hne : ∀ j, i₁ j ≠ i₂ j)
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (h00 : ∀ j, ∀ v : Symp (X (Fin.natAdd Nt j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.natAdd Nt j)).out
        ((X (Fin.natAdd Nt j)).circ.frag.outFrame v 0)) ∈ Sp0 j)
    (w : Finset (JointLoc (steaneTowers X fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers X fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers X fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κ' Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ' Ψ x = 1) :
    (∑ ω : JointSampleOf (steaneTowers X fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ¬ TeleInitGood H C hNi fin τX τZ decS decS₁ Γ effX effZ X (fun _ => ℓ) Sp Sp0 i₁ i₂ ω,
        jointWeight w κ' ω) ≤ ε := by
  have h0' : ∀ k, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈ Fin.append Sp Sp0 k := by
    intro k
    induction k using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact h0 i
    | right j =>
      rw [Fin.append_right]
      exact h00 j
  have hcX : ∀ e : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T,
      #(univ.filter fun ko : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι =>
        Fin.append (fun k => C.pl k) (fun j => initPl (C.initRound hNi) i₁ i₂ j) ko.1 ko.2 = e) ≤
        Vd := fun e =>
    (card_le_one.2 fun a ha b hb => C.append_pl_initPl_injective hNi i₁ i₂ hne
      ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)).trans hVd
  have hcZ : ∀ e : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T,
      #(univ.filter fun ko : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι =>
        Fin.append (fun k => C.pl k) (fun j => initPl (C.initRound hNi) i₁ i₂ j) ko.1 ko.2 = e) ≤
        Vd := fun e =>
    (card_le_one.2 fun a ha b hb => C.append_pl_initPl_injective hNi i₁ i₂ hne
      ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)).trans hVd
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => jointWeight_nonneg hw hκ0 ω)
    (h (C.mat false) (C.teleStep_mat false) (C.meas ∪ fin) τX τZ decS hdecS decS₁ hdecS₁ Λ effX
      effZ hsX hsZ hKX hKZ X hX (Fin.append Sp Sp0) h0' w hw κ' hκ0 hκ1 _ _ hcX hcZ)
  intro ω hω
  rw [mem_filter] at hω ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hc
  obtain ⟨ht, hf⟩ := not_or.1 hc
  have hmem := fun k => add_supportedRep_mem (not_exists_not.1 ht k)
  refine hω.2 ⟨hmem, fun y hy => ?_⟩
  unfold towerInjX towerInjZ at hf
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hf
  simp only [Fin.append_left, Fin.append_right] at hf
  rw [add_comm (∑ k : Fin Nt, _), add_comm (∑ k : Fin Nt, _), ← add_assoc, ← add_assoc] at hf
  -- the points whose halves have zero syndrome
  let SF : Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :=
    (LinearMap.ker (hgpSympCheck H).mulVecLin).comap fstBlock ⊓
      (LinearMap.ker (hgpSympCheck H).mulVecLin).comap sndBlock
  have hSF : ∀ c, towerAnc X (fun _ => ℓ) ω c + y c +
      supportedRep (Fin.append Sp Sp0 c) (towerAnc X (fun _ => ℓ) ω c)
        (pairRegion (towerReg X (fun _ => ℓ) ω c)) ∈ SF := by
    intro c
    have hs : ∀ v ∈ Fin.append Sp Sp0 c, v ∈ SF := by
      induction c using Fin.addCases with
      | left k => rw [Fin.append_left]; exact fun v hv => hSp k v hv
      | right j => rw [Fin.append_right]; exact fun v hv => hSp0 j v hv
    rw [add_right_comm]
    exact SF.add_mem (hs _ (hmem c)) (hy c)
  exact teleChain_frame_init_of_not_fail H C hNi fin τX τZ decS decS₁ Γ hΓS (fun _ => SF)
    (fun _ v hv => hv) i₁ i₂ (fun _ => SF) (fun _ v hv => hv) _ _ _ _
    (fun k => towerAnc X (fun _ => ℓ) ω (Fin.castAdd Ni k) + y (Fin.castAdd Ni k)) _
    (fun k => by simpa using hSF (Fin.castAdd Ni k))
    (fun j => towerAnc X (fun _ => ℓ) ω (Fin.natAdd Nt j) + y (Fin.natAdd Nt j)) _
    (fun j => by simpa using hSF (Fin.natAdd Nt j)) hf

section Readout

variable {O : Type*} [AddCommGroup O] [Module F2 O]

/-- **The initial errors of prepared blocks have zero syndrome and joint logical read-out in the
logical subspace** `W` of `Fin B → O`, when the halves of every pair error have zero syndrome and
the joint read-out of every pair error alone, placed on its two blocks, lies in `W`. -/
theorem prep_defect_mem {H : Matrix κ ι F2} (i₁ i₂ : Fin Ni → Fin B)
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (W : Submodule F2 (Fin B → O))
    (s0 : Fin Ni → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hs0 : ∀ j, hgpSympCheck H *ᵥ fstBlock (s0 j) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (s0 j) = 0 ∧
      (fun i => rd (initBlock i₁ i₂ (Pi.single j (fstBlock (s0 j)))
        (Pi.single j (sndBlock (s0 j))) i)) ∈ W) :
    (∀ i, hgpSympCheck H *ᵥ initErr i₁ i₂ s0 i = 0) ∧ (fun i => rd (initErr i₁ i₂ s0 i)) ∈ W := by
  constructor
  · intro i
    simp only [initErr, initBlock, mulVec_sum, mulVec_add]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨h1, h2, -⟩ := hs0 j
    split_ifs <;> simp [h1, h2]
  · have e : (fun i => rd (initErr i₁ i₂ s0 i)) = ∑ j, fun i => rd (initBlock i₁ i₂
        (Pi.single j (fstBlock (s0 j))) (Pi.single j (sndBlock (s0 j))) i) := by
      funext i
      rw [Finset.sum_apply, ← map_sum, initErr, initBlock_eq_sum_single]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => (hs0 j).2.2

private theorem f2_out {V : Type*} [AddCommGroup V] [Module F2 V] (a b c d e : V) :
    a + b + c = (a + d) + e + (b + c + d + e) := by
  have hd : d + d = 0 := by rw [← two_smul F2 d, show (2 : F2) = 0 from rfl, zero_smul]
  have he : e + e = 0 := by rw [← two_smul F2 e, show (2 : F2) = 0 from rfl, zero_smul]
  calc a + b + c = a + b + c + (d + d) + (e + e) := by rw [hd, he, add_zero, add_zero]
    _ = _ := by abel

omit [Fintype κ] [Fintype ι] in
private theorem rd_eq_of_mem {H : Matrix κ ι F2} {rd : Symp (Qb κ ι) F2 →ₗ[F2] O}
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) {f b c d e : Symp (Qb κ ι) F2}
    (h : b + c + d + e ∈ hgpSympStab H) : rd (f + b + c) = rd (f + d) + rd e := by
  rw [f2_out f b c d e, map_add, map_add, hrd _ h, add_zero]

/-- **On a run correct up to carried defects, the corrected outcome is the logical run of the
shifted initial read-outs.** For an ideal tape (initial points `π0` of zero syndrome, ancilla
pairs satisfying the pair relation) and a run correct up to carried defects with pair errors in
the residual subspaces `pairStab` and initial errors `e0` of zero syndrome, the corrected outcome
of every final read-out after the last step is the logical run of the read-outs of
`π0 i` plus those of `e0 i`. -/
theorem teleOut_eq_logicalRun_of_good {H : Matrix κ ι F2} {C : TeleChain B T Nt}
    {fin : Finset (Fin (T + 1) × Fin B)}
    {τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S}
    {τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S}
    {decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)}
    {decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)} {G : Fin Nt → HGPCSSGate H}
    {a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T} {b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T}
    {p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2} {e0 : Fin B → Symp (Qb κ ι) F2}
    (hgood : TeleFrameGoodDefect H C fin τX τZ decS decS₁ (fun k => (G k).frame) a b p e0)
    (hp : ∀ k, p k ∈ (G k).pairStab) (he0 : ∀ i, hgpSympCheck H *ᵥ e0 i = 0)
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (lk : Fin B × Fin B → (Fin B → O) → Fin B → O)
    (hlk : ∀ e F i, rd (TeleChain.linkSymp e F i) = lk e (fun j => rd (F j)) i)
    (hlk_add : ∀ e F G, lk e (F + G) = lk e F + lk e G) (M : Fin Nt → O →ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = M j (rd v))
    (π0 : Fin B → Symp (Qb κ ι) F2) (hπ0 : ∀ i, hgpSympCheck H *ᵥ π0 i = 0)
    (u₁ u₂ : Fin Nt → Symp (Qb κ ι) F2)
    (hpair : ∀ j, (G j).frame (u₁ j) + u₂ j ∈ hgpSympStab H)
    {m : Fin (T + 1) × Fin B} (hm : m ∈ fin) (hlate : C.start + C.period * Nt ≤ m.1) :
    teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) rd 0
        (C.idealRec TeleChain.linkSymp π0 u₁ u₂)
        (fun m => C.idealRun TeleChain.linkSymp π0 u₂ Nt m.2) a b m =
      C.logicalRun lk M (fun i => rd (π0 i) + rd (e0 i)) Nt m.2 := by
  have h2 := (hgood (C.idealRec TeleChain.linkSymp π0 u₁ u₂) 0).2 m hm hlate
  have hδ : ∀ k, (G k).frame (fstBlock (p k)) + sndBlock (p k) ∈ hgpSympStab H := fun k => by
    rw [add_comm]
    exact (hp k).2
  have hD : rd (C.blockRun TeleChain.linkSymp e0 (fun k F => (G k).frame (fstBlock (p k)) +
      sndBlock (p k) + (G k).frame (F (C.gate k).data)) Nt m.2) =
      C.logicalRun lk M (fun i => rd (e0 i)) Nt m.2 :=
    C.blockRun_comp_of_inv (fun v => hgpSympCheck H *ᵥ v = 0) (mulVec_zero _) rd (map_zero rd)
      TeleChain.linkSymp lk (fun e F hF => hgpSympCheck_linkSymp e F hF)
      (fun e F _ => hlk e F)
      e0 he0 _ (fun k x => M k (x (C.gate k).data))
      (fun k F hF => by
        rw [mulVec_add, hgpSympCheck_mulVec_of_mem H (hδ k), zero_add]
        exact (G k).hgpSympCheck_frame _ (hF _))
      (fun k F hF => by rw [map_add, hrd _ (hδ k), zero_add, hM k _ (hF _)]) Nt m.2
  unfold teleOut
  beta_reduce
  rw [rd_eq_of_mem hrd h2, hD,
    rd_ideal_eq_logicalRun C G rd hrd lk hlk M hM π0 hπ0 u₁ u₂ hpair m.2]
  exact (C.blockRun_add _ _ _ hlk_add (fun i => rd (π0 i))
    (fun i => rd (e0 i))
    (fun j x => M j (x (C.gate j).data)) (fun j x => M j (x (C.gate j).data))
    (fun j x => M j (x (C.gate j).data)) (fun k F G => by simp [map_add]) Nt m.2).symm

end Readout

section Law

/-- **The uniform law on a subspace is invariant under translation by its elements.** -/
theorem pushforward_add_unifOn {X : Type*} [AddCommGroup X] [Module F2 X] [Fintype X]
    [DecidableEq X] {W : Submodule F2 X} {a : X} (ha : a ∈ W) :
    pushforward (fun x => x + a) (LogicalCSS.unifOn W) = LogicalCSS.unifOn W := by
  funext y
  simp only [pushforward]
  rw [show (univ.filter fun x => x + a = y) = {y - a} by
    ext x
    simp [eq_sub_iff_add_eq], sum_singleton, sub_eq_add_neg,
    LogicalCSS.unifOn_add_of_mem (W.neg_mem ha)]

/-- **A law on a product with a product weight is a mixture**: the law of `F` under
`jw ω * ν r` is the mixture with weights `jw ω` of the laws of `F (ω, ·)` under `ν`. -/
theorem pushforward_prod_eq_mixture {Ω R β : Type*} [Fintype Ω] [Fintype R] [DecidableEq β]
    (F : Ω × R → β) (jw : Ω → ℝ) (ν : R → ℝ) :
    pushforward F (fun x => jw x.1 * ν x.2) =
      fun y => ∑ ω, jw ω * pushforward (fun r => F (ω, r)) ν y := by
  funext y
  simp only [pushforward]
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

/-- **The `X`-sector errors of a sample of the joint noise with prepared initial blocks**: the
extraction errors at the faulty locations of the effects `effX`, the `X` parts of the initial
pairs prepared by the towers `Fin.natAdd Nt j` and injected at the start of round `period * j`
on the blocks `i₁ j`, `i₂ j`, the `X` parts of the ancilla pairs prepared by the towers
`Fin.castAdd Ni k` and injected along the chain, and the flips of the faulty read-out
locations. -/
noncomputable def initTeleErrX {H : Matrix κ ι F2} (C : TeleChain B T Nt) (hNi : Ni ≤ C.off)
    (G : Fin Nt → HGPCSSGate H) (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (ℓ : ℕ)
    (i₁ i₂ : Fin Ni → Fin B) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (ω : JointSampleOf (steaneTowers (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k))
      fun _ => ℓ) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)) :
    SectorErr (Fin B) (Qb κ ι) (κ × ι) S T :=
  (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 +
      ∑ j, pairInjX (initPl (C.initRound hNi) i₁ i₂ j)
        (towerAnc (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) (fun _ => ℓ) ω
          (Fin.natAdd Nt j)) +
      ∑ k, pairInjX (C.pl k) (towerAnc (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k))
        (fun _ => ℓ) ω (Fin.castAdd Ni k)),
    readFlip ω.1.1.toLeft ω.1.2.1.1.2)

/-- **The `Z`-sector errors of a sample of the joint noise with prepared initial blocks**, as in
`initTeleErrX`. -/
noncomputable def initTeleErrZ {H : Matrix κ ι F2} (C : TeleChain B T Nt) (hNi : Ni ≤ C.off)
    (G : Fin Nt → HGPCSSGate H) (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (ℓ : ℕ)
    (i₁ i₂ : Fin Ni → Fin B) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (ω : JointSampleOf (steaneTowers (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k))
      fun _ => ℓ) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)) :
    SectorErr (Fin B) (Qb κ ι) (ι × κ) S T :=
  (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 +
      ∑ j, pairInjZ (initPl (C.initRound hNi) i₁ i₂ j)
        (towerAnc (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) (fun _ => ℓ) ω
          (Fin.natAdd Nt j)) +
      ∑ k, pairInjZ (C.pl k) (towerAnc (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k))
        (fun _ => ℓ) ω (Fin.castAdd Ni k)),
    readFlip ω.1.1.toLeft ω.1.2.1.2.2)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The law of a chain of teleported gates with prepared initial blocks is close to the law of
the logical run** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 5). Let `rd` be a
read-out vanishing on the stabilizers which sees the links as the additive action `lk` on
read-outs (`hlk`, `hlk_add`) and on which gate `j` acts by `M j` (`hM`). Let the joint read-outs
of the initial points of the ideal tape `ν` be uniform on a subspace `W` of `Fin B → O` (`hπ`),
and let every element of the residual subspace `Sp0 j` of initial pair `j` have halves of zero
syndrome whose joint read-out on the blocks `i₁ j`, `i₂ j` lies in `W` (`hSp0`). The subspace `W`
need not be a product over the blocks, so entangled initial pairs such as encoded Bell pairs are
covered. Then the joint law of the corrected final read-outs, under the tower-and-extraction
noise and the ideal tape, is within `ε` in total variation of the law of the final values of the
logical run started from a uniform point of `W`. On a good sample the read-out is the logical run
from the ideal logical inputs shifted by the joint read-out of the initial errors, which lies in
`W` (`prep_defect_mem`); the uniform law on `W` is invariant under the shift, and the bound
follows by mixing over the noise. The pointwise statement is false: a good tower may leave a
logical operator fixing its state. -/
theorem TeleTowerBound.tvDist_logical_init_le {H : Matrix κ ι F2} {s K' Vd ℓ : ℕ}
    {p ε : ℝ}
    (h : TeleTowerBound H S T B s K' Vd ℓ (Nt + Ni) p ε) (hVd : 1 ≤ Vd) (C : TeleChain B T Nt)
    (hNi : Ni ≤ C.off) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (G : Fin Nt → HGPCSSGate H)
    {O : Type*} [AddCommGroup O] [Module F2 O] [Fintype O] [DecidableEq O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (lk : Fin B × Fin B → (Fin B → O) → Fin B → O)
    (hlk : ∀ e F i, rd (TeleChain.linkSymp e F i) = lk e (fun j => rd (F j)) i)
    (hlk_add : ∀ e F G, lk e (F + G) = lk e F + lk e G) (M : Fin Nt → O →ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = M j (rd v))
    (W : Submodule F2 (Fin B → O)) (i₁ i₂ : Fin Ni → Fin B)
    (hne : ∀ j, i₁ j ≠ i₂ j)
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 ∧
        (fun i => rd (initBlock i₁ i₂ (Pi.single j (fstBlock v)) (Pi.single j (sndBlock v)) i)) ∈
          W)
    (h00 : ∀ j, ∀ v : Symp (cssState (V0 j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssState (V0 j)).out ((cssState (V0 j)).circ.frag.outFrame v 0)) ∈
        Sp0 j)
    (w : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers
          (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κ' Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ' Ψ x = 1)
    {R : Type*} [Fintype R] (ν : R → ℝ) (hν : IsProbDist ν)
    (π0 : R → Fin B → Symp (Qb κ ι) F2) (hπ0 : ∀ r i, hgpSympCheck H *ᵥ π0 r i = 0)
    (u₁ u₂ : R → Fin Nt → Symp (Qb κ ι) F2)
    (hpair : ∀ r j, (G j).frame (u₁ r j) + u₂ r j ∈ hgpSympStab H)
    (hπ : pushforward (fun r i => rd (π0 r i)) ν = LogicalCSS.unifOn W)
    (hfin : ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1) :
    tvDist
      (pushforward
        (fun ωr : JointSampleOf (steaneTowers
            (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              R =>
          fun m : fin => teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) rd 0
            (C.idealRec TeleChain.linkSymp (π0 ωr.2) (u₁ ωr.2) (u₂ ωr.2))
            (fun m => C.idealRun TeleChain.linkSymp (π0 ωr.2) (u₂ ωr.2) Nt m.2)
            (initTeleErrX C hNi G V0 ℓ i₁ i₂ effX ωr.1)
            (initTeleErrZ C hNi G V0 ℓ i₁ i₂ effZ ωr.1) m.1)
        fun ωr => jointWeight w κ' ωr.1 * ν ωr.2)
      (pushforward (fun x0 => fun m : fin => C.logicalRun lk M x0 Nt m.1.2)
        (LogicalCSS.unifOn W)) ≤ ε := by
  have hSpG : ∀ k, ∀ v ∈ (G k).pairStab,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := fun k v hv => by
    refine ⟨hv.1, ?_⟩
    have hself : (G k).frame (fstBlock v) + (G k).frame (fstBlock v) = 0 := by
      rw [← two_smul F2, show (2 : F2) = 0 from rfl, zero_smul]
    have e : sndBlock v = (sndBlock v + (G k).frame (fstBlock v)) +
        (G k).frame (fstBlock v) := by rw [add_assoc, hself, add_zero]
    rw [e, mulVec_add, hgpSympCheck_mulVec_of_mem H hv.2,
      (G k).hgpSympCheck_frame _ hv.1, add_zero]
  have bound := h.teleChain_init hVd C hNi fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ
    hKX hKZ (fun k => (G k).frame) (fun k => (G k).frame_mem_hgpSympStab)
    (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) (fun k => cssState_isTowerPrep _)
    (fun k => (G k).pairStab) hSpG (fun k => by rw [Fin.append_left]; exact (G k).h0) i₁ i₂ hne
    Sp0 (fun j v hv => ⟨(hSp0 j v hv).1, (hSp0 j v hv).2.1⟩)
    (fun j => by rw [Fin.append_right]; exact h00 j) w hw κ' hκ0 hκ1
  rw [pushforward_prod_eq_mixture
    (Ω := JointSampleOf (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)) _
    (jointWeight w κ') ν]
  set L0 := pushforward (fun x0 => fun m : fin =>
    C.logicalRun lk M x0 Nt m.1.2)
    (LogicalCSS.unifOn W) with hL0
  have hL : L0 = fun x => ∑ ω : JointSampleOf (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T),
      jointWeight w κ' ω * L0 x := by
    funext x
    have h1 : (∑ ω : JointSampleOf (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T),
      jointWeight w κ' ω) = 1 :=
      sum_jointWeight hw hκ1
    calc L0 x = 1 * L0 x := (one_mul _).symm
      _ = _ := by
        rw [← h1]
        exact Finset.sum_mul _ _ _
  rw [hL]
  refine (tvDist_mixture_mixture_le (fun ω => jointWeight_nonneg hw hκ0 ω)
    (fun ω => isProbDist_pushforward _ hν)
    (fun _ => isProbDist_pushforward _ (LogicalCSS.isProbDist_unifOn _))
    (fun ω => ¬ TeleInitGood H C hNi fin τX τZ decS decS₁ (fun k => (G k).frame) effX effZ _
      (fun _ => ℓ) (fun k => (G k).pairStab) Sp0 i₁ i₂ ω) ?_).trans
    (le_trans (le_of_eq (by congr)) bound)
  intro ω hω
  rw [not_not] at hω
  obtain ⟨hmem, hgood⟩ := hω
  have hgood := hgood 0 fun _ => by simp
  simp only [Pi.zero_apply, add_zero] at hgood
  have hp : ∀ k, _ ∈ (G k).pairStab := fun k => by simpa using hmem (Fin.castAdd Ni k)
  have hs0 : ∀ j, _ ∈ Sp0 j := fun j => by simpa using hmem (Fin.natAdd Nt j)
  obtain ⟨he0, ha⟩ := prep_defect_mem i₁ i₂ rd W _ (fun j => hSp0 j _ (hs0 j))
  set a : Fin B → O := (fun i => rd (initErr i₁ i₂ (fun j =>
      towerAnc (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) (fun _ => ℓ) ω
        (Fin.natAdd Nt j) +
      supportedRep (Sp0 j) (towerAnc (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k))
        (fun _ => ℓ) ω (Fin.natAdd Nt j))
        (pairRegion (towerReg (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k))
          (fun _ => ℓ) ω (Fin.natAdd Nt j)))) i)) with ha_def
  calc _ = pushforward ((fun x0 => fun m : fin =>
        C.logicalRun lk M x0 Nt m.1.2) ∘ (fun x => x + a) ∘
          (fun r i => rd (π0 r i))) ν := by
        congr 1
        funext r m
        exact teleOut_eq_logicalRun_of_good hgood hp he0 rd hrd lk hlk hlk_add _ hM (π0 r)
          (hπ0 r) (u₁ r) (u₂ r) (hpair r) m.2 (hfin _ m.2)
    _ = L0 := by
        rw [pushforward_comp, pushforward_comp, hπ, pushforward_add_unifOn ha]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of a chain of teleported gates with prepared initial blocks, each final block
measured in the `Z` or in the `X` basis, is close to the Born law of the logical circuit**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 5). Let `rdx` read the `X` parts and `rdz`
the `Z` parts, both vanishing on the stabilizers, with logical outcomes paired by a nondegenerate
pairing `β`, and let gate `j` act on them by `Mx j` and `Mz j`, adjoint to each other's inverses
(`hadj`). Let the joint read-outs of both parts of the initial points of the ideal tape `ν` be
uniform on a subspace `J` of the phase-space description `jointSpace β W` of a logical subspace
`W` (`hπ`, `hJ`), such that every element of `jointSpace β W` has the logical run of an element of
`J` on the read blocks `fin` (`hJD`), and let the joint read-outs of the halves of every element
of the residual subspace `Sp0 j` of initial pair `j` lie in `J` (`hSp0`). Then the law of the
corrected final read-outs on the alive blocks `fin`, block `i` decoded by `rdz` when it is
measured in the `X` basis (`bas i = true`) and by `rdx` otherwise, is within `ε` in total
variation of the Born law of the logical circuit `TeleChain.logicalCirc false Mx Nt` on the
logical CSS state `|W⟩`, measured in the bases `bas`. This is
`TeleTowerBound.tvDist_logical_init_le` for the read-out of both parts, followed by the
reduction of each block to the read-out of its basis and `TeleChain.logicalLaw_eq_born`. -/
theorem TeleTowerBound.tvDist_born_init_le {H : Matrix κ ι F2} {s K' Vd ℓ : ℕ}
    {p ε : ℝ}
    (h : TeleTowerBound H S T B s K' Vd ℓ (Nt + Ni) p ε) (hVd : 1 ≤ Vd) (C : TeleChain B T Nt)
    (hNi : Ni ≤ C.off) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (G : Fin Nt → HGPCSSGate H)
    {X0 Y0 : Type*} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrdx : ∀ s ∈ hgpSympStab H, rdx s = 0) (hrdz : ∀ s ∈ hgpSympStab H, rdz s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, β x y = 0) → y = 0) (Mx : Fin Nt → X0 ≃ₗ[F2] X0)
    (Mz : Fin Nt → Y0 ≃ₗ[F2] Y0) (hadj : ∀ j x z, β (Mx j x) (Mz j z) = β x z)
    (hMx : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rdx ((G j).frame v) = Mx j (rdx v))
    (hMz : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rdz ((G j).frame v) = Mz j (rdz v))
    (W : Submodule F2 (Fin B → X0)) (i₁ i₂ : Fin Ni → Fin B)
    (hne : ∀ j, i₁ j ≠ i₂ j)
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (J : Submodule F2 (Fin B → X0 × Y0)) (hJ : J ≤ LogicalCSS.jointSpace β W)
    (hJD : ∀ p ∈ LogicalCSS.jointSpace β W, ∃ q ∈ J, ∀ m ∈ fin,
      C.logicalRun TeleChain.linkXZ (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) p
          Nt m.2 =
        C.logicalRun TeleChain.linkXZ (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) q
          Nt m.2)
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 ∧
        (fun i => (rdx.prod rdz) (initBlock i₁ i₂ (Pi.single j (fstBlock v))
          (Pi.single j (sndBlock v)) i)) ∈ J)
    (h00 : ∀ j, ∀ v : Symp (cssState (V0 j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssState (V0 j)).out ((cssState (V0 j)).circ.frag.outFrame v 0)) ∈
        Sp0 j)
    (w : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers
          (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κ' Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ' Ψ x = 1)
    {R : Type*} [Fintype R] (ν : R → ℝ) (hν : IsProbDist ν)
    (π0 : R → Fin B → Symp (Qb κ ι) F2) (hπ0 : ∀ r i, hgpSympCheck H *ᵥ π0 r i = 0)
    (u₁ u₂ : R → Fin Nt → Symp (Qb κ ι) F2)
    (hpair : ∀ r j, (G j).frame (u₁ r j) + u₂ r j ∈ hgpSympStab H)
    (hπ : pushforward (fun r i => (rdx.prod rdz) (π0 r i)) ν = LogicalCSS.unifOn J)
    (bas : Fin B → Bool)
    (hfin : ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1) (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) :
    tvDist
      (pushforward
        (fun ωr : JointSampleOf (steaneTowers
            (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              R =>
          fun m : fin => LogicalCSS.selPair (bas m.1.2)
            (teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) (rdx.prod rdz) 0
              (C.idealRec TeleChain.linkSymp (π0 ωr.2) (u₁ ωr.2) (u₂ ωr.2))
              (fun m => C.idealRun TeleChain.linkSymp (π0 ωr.2) (u₂ ωr.2) Nt m.2)
              (initTeleErrX C hNi G V0 ℓ i₁ i₂ effX ωr.1)
              (initTeleErrZ C hNi G V0 ℓ i₁ i₂ effZ ωr.1) m.1))
        fun ωr => jointWeight w κ' ωr.1 * ν ωr.2)
      (pushforward (fun y : Fin B → X0 × Y0 => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.mixedAmp β bas
          (LogicalCSS.permVec (C.logicalCirc false Mx Nt) (LogicalCSS.cssVec W)) y‖ ^ 2) ≤ ε := by
  set sel : (fin → X0 × Y0) → fin → X0 × Y0 := fun q m => LogicalCSS.selPair (bas m.1.2) (q m)
  have hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0 := fun s hs =>
    Prod.ext (hrdx s hs) (hrdz s hs)
  let g : (Fin B → X0 × Y0) →+ (fin → X0 × Y0) := AddMonoidHom.mk'
    (fun p m => C.logicalRun TeleChain.linkXZ
      (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) p Nt m.1.2)
    fun p q => funext fun m => C.blockRun_add _ _ _ TeleChain.linkXZ_add p q _ _ _
      (fun k F G => by simp [map_add]) Nt m.1.2
  have hJS := LogicalCSS.pushforward_unifOn_eq_of_le g hJ fun p hp => by
    obtain ⟨q, hq, hpq⟩ := hJD p hp
    exact ⟨q, hq, funext fun m => hpq m.1 m.2⟩
  rw [← C.logicalLaw_eq_born β hl hr Mx Mz hadj W bas fin hlive]
  have e1 : pushforward (fun p => fun m : fin => LogicalCSS.selPair (bas m.1.2)
      (C.logicalRun TeleChain.linkXZ (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) p
        Nt m.1.2)) (LogicalCSS.unifOn (LogicalCSS.jointSpace β W)) =
      pushforward sel (pushforward (⇑g) (LogicalCSS.unifOn J)) := by
    rw [hJS, ← pushforward_comp]
    rfl
  rw [e1]
  refine le_trans (le_of_eq ?_) ((tvDist_pushforward_le sel _ _).trans
    (h.tvDist_logical_init_le hVd C hNi fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX
    effZ hsX hsZ hKX hKZ G (rdx.prod rdz) hrd TeleChain.linkXZ
    (TeleChain.prod_linkSymp rdx rdz hrdX hrdZ) TeleChain.linkXZ_add
    (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap)
    (fun j v hv => Prod.ext (hMx j v hv) (hMz j v hv)) _ i₁ i₂ hne V0 Sp0 hSp0 h00 w hw κ' hκ0
    hκ1 ν hν π0 hπ0 u₁ u₂ hpair hπ hfin))
  congr 1
  rw [← pushforward_comp]
  rfl

end Law

end SingleShotCSS
