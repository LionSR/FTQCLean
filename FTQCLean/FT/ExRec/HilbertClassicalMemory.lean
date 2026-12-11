/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertChannelCircuit

/-!
# Channel circuits with a noiseless classical memory under arbitrary block-local CP faults

In `HilbertStrip.ChCircuit` a classical outcome is written into a dephased qudit of the
register. A faulty location acting on that qudit may leave it in any state, and a location
controlled by an outcome must act on the qudit holding it. In the book's model classical
computation is noiseless and instantaneous (Gottesman, Definition 10.1, item 5): outcomes go to a
classical memory that is never faulty, and later locations may be chosen as arbitrary, even
nonlinear, functions of it. This file sets up that model and its multi-level threshold.

## The model

* `HilbertStrip.CKFam X M`: a **memory-controlled instrument** on the register `X` with memory
  `M`: for every memory value a family of Kraus operators, and for every Kraus operator the next
  memory value. `CKFam.step` is its action on classical-quantum states `M → Matrix X X ℂ` (the
  unnormalized branch of every memory value); `CKFam.comp`, `CKFam.chain` compose them.
* `HilbertStrip.CMCircuit n L M Out`: `n + 2` locations in time order. The location `j` has
  outcomes `O j`; given the memory `m`, its ideal action is the pure instrument
  `o ↦ gate j m o` (one Kraus operator per outcome, a projective instrument: unitaries,
  classically controlled unitaries, measurements, preparations), and the memory becomes
  `upd j m o`. The readout `read m x` uses the final memory and the computational-basis readout.
* `CMCircuit.Realization R F` (**noisy circuit, Definitions 10.2, 10.3 with noiseless classical
  memory**): an environment `R` with any initial state, a *realization memory* `Mr` with a
  projection `proj : Mr → M` (classical side information of the noise: earlier outcomes in
  finer detail, which faulty locations may read), and at every location a memory-controlled
  instrument on the register and the environment. Every Kraus operator reports an outcome
  `outc`; the memory of the circuit is updated **noiselessly** from it (`proj_nxt`), whatever the
  fault. Outside the fault path `F` a location is ideal (`IdealCM`): each Kraus operator is
  `gate j m (outc k) ⊗ A k` with the environment operators of every outcome trace preserving.
* `CMCircuit.LocalRealization`, `CMCircuit.noisyLocalAny`: block-local faults (every location acts
  on its blocks and their environments only; faulty ones arbitrarily, adaptively in the memory).
* `HilbertMB.CMLevel`: one level of a tower (Lemma 14.5 with the closure of the noise class).

## Main results

* `CKFam.step_comp`, `CKFam.step_chain_add`: composition of memory-controlled instruments.
* `CMCircuit.Realization.ptr_state_of_empty` (**without faults the reduced state on the register,
  summed over the realization memories above a memory value, is the ideal state**) and
  `CMCircuit.Realization.out_eq_ideal_of_empty`.
* `CMCircuit.Realization.isProbDist_out`, `CMCircuit.isProbDist_ideal`.
* `HilbertMB.CMLevel.levelReduction`, `HilbertMB.CMLevel.levelReduces`,
  `HilbertMB.toleratesRate_cmTower`, `HilbertMB.statDist_le_cmTower` (**Theorem 10.4 for circuits
  with noiseless classical memory and classical control under arbitrary block-local CP faults,
  multi-level, from one-level data**).

`FTQCLean.FT.ExRec.HilbertClassicalMemoryLevel` discharges `CMLevel` at every level for a family
closed under compilation with genuinely nonlinear classical processing.

## Remarks on the model

* The realization memory is needed for the level reduction to close: at the level below, the
  memory holds the raw records of the gadgets (for instance seven measured bits per logical
  measurement), and the decoded memory of the level above is a function of it. The noise of a
  simulated location may depend on the raw records, which are therefore realization memory of the
  level above. Faulty locations may therefore exchange classical information through the
  controller, which a `ChCircuit` realization with block-local environments cannot express; the
  levels of this tower are therefore not obtained from `ChLevel`, and the existing channel towers
  are not transferred here.
* Ideal locations are pure projective instruments. Locations with several Kraus operators and no
  recorded outcome (a reset without record) are written with their outcome recorded and ignored by
  `upd`.
* Faults here may read the whole memory, which is more than the book's Definition 10.3 allows.
  With EC gadgets between locations, the per-level hypothesis `CMLevel` fails for this noise class:
  a faulty location can read the records of an EC gadget cut from its exRec. The narrower class
  in `FTQCLean.FT.ExRec.HilbertMemoryViewNoise` (faults see the memory only through the selected
  instrument) and its tower reduction `toleratesRate_cmTowerV` are the target for EC between levels.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5: noiseless, instantaneous classical computation),
Definitions 10.2, 10.3, 10.5, 10.6, Theorem 10.4, Section 14.3 (Lemma 14.5, Theorems 14.6,
14.7, eqs. (14.50), (14.57)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

/-! ### Memory-controlled instruments -/

/-- **A memory-controlled instrument** on the register with basis `X` and the classical memory
`M`: for every memory value `m` a finite family of Kraus operators `fam m`, and for every Kraus
operator the next memory value. Classical control (the choice of the operators from the memory)
and the classical processing of the outcome (`nxt`) are noiseless. -/
structure CKFam (X M : Type) where
  /-- The Kraus operators applied when the memory is `m`. -/
  fam : M → KFam X
  /-- The memory after the Kraus operator `k`. -/
  nxt : ∀ m, (fam m).idx → M

namespace CKFam

variable {X M : Type}

/-- Every branch is trace preserving. -/
def IsTP [Fintype X] [DecidableEq X] (F : CKFam X M) : Prop :=
  ∀ m, (F.fam m).IsTP

/-- **The action on classical-quantum states**: the branch of the memory `m'` collects the
Kraus operators of every memory `m` leading to `m'`. -/
def step [Fintype X] [Fintype M] [DecidableEq M] (F : CKFam X M) (ρ : M → Matrix X X ℂ) :
    M → Matrix X X ℂ :=
  fun m' => ∑ m, ∑ k, if F.nxt m k = m' then (F.fam m).op k * ρ m * ((F.fam m).op k)ᴴ else 0

/-- The identity. -/
def one [DecidableEq X] : CKFam X M :=
  ⟨fun _ => KFam.one, fun m _ => m⟩

/-- **The composition**: first `F`, then `G` controlled by the memory after `F`. -/
def comp [Fintype X] (G F : CKFam X M) : CKFam X M where
  fam m := ⟨Σ a : (F.fam m).idx, (G.fam (F.nxt m a)).idx,
    fun p => (G.fam (F.nxt m p.1)).op p.2 * (F.fam m).op p.1⟩
  nxt m p := G.nxt (F.nxt m p.1) p.2

section Fin

variable [Fintype X] [Fintype M] [DecidableEq M]

theorem step_one [DecidableEq X] (ρ : M → Matrix X X ℂ) : (one : CKFam X M).step ρ = ρ := by
  funext m'
  change ∑ m, ∑ _k : Unit, (if m = m' then (1 : Matrix X X ℂ) * ρ m * (1 : Matrix X X ℂ)ᴴ
    else 0) = ρ m'
  simp only [Fintype.sum_unique, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  rw [Finset.sum_ite_eq' univ m' ρ, ite_eq_left (mem_univ _)]

theorem step_comp (G F : CKFam X M) (ρ : M → Matrix X X ℂ) :
    (G.comp F).step ρ = G.step (F.step ρ) := by
  funext m''
  simp only [step]
  symm
  calc ∑ m', ∑ b, (if G.nxt m' b = m'' then (G.fam m').op b *
        (∑ m, ∑ a, if F.nxt m a = m' then (F.fam m).op a * ρ m * ((F.fam m).op a)ᴴ else 0) *
          ((G.fam m').op b)ᴴ else 0)
      = ∑ m', ∑ b, ∑ m, ∑ a, (if F.nxt m a = m' then (if G.nxt m' b = m'' then
          (G.fam m').op b * ((F.fam m).op a * ρ m * ((F.fam m).op a)ᴴ) * ((G.fam m').op b)ᴴ
            else 0) else 0) := by
        refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs with h
        · rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
        · simp
    _ = ∑ m, ∑ a, ∑ m', ∑ b, (if F.nxt m a = m' then (if G.nxt m' b = m'' then
          (G.fam m').op b * ((F.fam m).op a * ρ m * ((F.fam m).op a)ᴴ) * ((G.fam m').op b)ᴴ
            else 0) else 0) := by
        rw [Finset.sum_congr rfl fun m' _ => (Finset.sum_comm.trans
          (Finset.sum_congr rfl fun m _ => Finset.sum_comm))]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m, ∑ a, ∑ b, (if G.nxt (F.nxt m a) b = m'' then
          (G.fam (F.nxt m a)).op b * ((F.fam m).op a * ρ m * ((F.fam m).op a)ᴴ) *
            ((G.fam (F.nxt m a)).op b)ᴴ else 0) := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (F.nxt m a) (fun m' _ hm' => Finset.sum_eq_zero fun b _ =>
          ite_eq_right (Ne.symm hm')) (fun h => absurd (mem_univ _) h)]
        exact Finset.sum_congr rfl fun b _ => ite_eq_left rfl
    _ = _ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        change _ = ∑ p : (Σ a : (F.fam m).idx, (G.fam (F.nxt m a)).idx),
          (if G.nxt (F.nxt m p.1) p.2 = m'' then
            ((G.fam (F.nxt m p.1)).op p.2 * (F.fam m).op p.1) * ρ m *
              ((G.fam (F.nxt m p.1)).op p.2 * (F.fam m).op p.1)ᴴ else 0)
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · simp only [conjTranspose_mul, Matrix.mul_assoc]
        · rfl

end Fin

theorem IsTP.comp [Fintype X] [DecidableEq X] {G F : CKFam X M} (hG : G.IsTP) (hF : F.IsTP) :
    (G.comp F).IsTP := by
  intro m
  unfold KFam.IsTP
  change ∑ p : (Σ a : (F.fam m).idx, (G.fam (F.nxt m a)).idx),
    ((G.fam (F.nxt m p.1)).op p.2 * (F.fam m).op p.1)ᴴ *
      ((G.fam (F.nxt m p.1)).op p.2 * (F.fam m).op p.1) = 1
  rw [Fintype.sum_sigma]
  calc ∑ a, ∑ b, ((G.fam (F.nxt m a)).op b * (F.fam m).op a)ᴴ *
        ((G.fam (F.nxt m a)).op b * (F.fam m).op a)
      = ∑ a, ((F.fam m).op a)ᴴ * (∑ b, ((G.fam (F.nxt m a)).op b)ᴴ *
          (G.fam (F.nxt m a)).op b) * (F.fam m).op a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by
        rw [Finset.sum_congr rfl fun a _ => by rw [hG (F.nxt m a), Matrix.mul_one]]
        exact hF m

theorem isTP_one [Fintype X] [DecidableEq X] : (one : CKFam X M).IsTP := fun _ => KFam.isTP_one

section Chain

variable [Fintype X] [DecidableEq X]

/-- The composition of `f a, f (a + 1), …, f (a + m - 1)`, applied in this order. -/
def chain (f : ℕ → CKFam X M) (a : ℕ) : ℕ → CKFam X M
  | 0 => one
  | m + 1 => (f (a + m)).comp (chain f a m)

theorem isTP_chain {f : ℕ → CKFam X M} (hf : ∀ p, (f p).IsTP) (a : ℕ) :
    ∀ m, (chain f a m).IsTP
  | 0 => isTP_one
  | m + 1 => (hf (a + m)).comp (isTP_chain hf a m)

theorem step_chain_add [Fintype M] [DecidableEq M] (f : ℕ → CKFam X M) (a m : ℕ)
    (ρ : M → Matrix X X ℂ) :
    ∀ m', (chain f a (m + m')).step ρ = (chain f (a + m) m').step ((chain f a m).step ρ)
  | 0 => by simp [chain, step_one]
  | m' + 1 => by
    rw [← Nat.add_assoc, chain, step_comp, step_chain_add f a m ρ m', chain, step_comp,
      Nat.add_assoc]

/-- **A trace-preserving memory-controlled instrument preserves the total trace.** -/
theorem sum_trace_step [Fintype M] [DecidableEq M] {F : CKFam X M} (hF : F.IsTP)
    (ρ : M → Matrix X X ℂ) :
    ∑ m', (F.step ρ m').trace = ∑ m, (ρ m).trace := by
  simp only [step, trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  calc ∑ k, ∑ m', (if F.nxt m k = m' then (F.fam m).op k * ρ m * ((F.fam m).op k)ᴴ
        else 0).trace
      = ∑ k, ((F.fam m).op k * ρ m * ((F.fam m).op k)ᴴ).trace := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single (F.nxt m k) (fun m' _ hm' => by rw [ite_eq_right (Ne.symm hm'),
          trace_zero]) (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
    _ = ((F.fam m).app (ρ m)).trace := by rw [KFam.app, trace_sum]
    _ = (ρ m).trace := KFam.trace_app (hF m) _

end Chain

/-- The branches stay positive semidefinite. -/
theorem posSemidef_step [Fintype X] [Fintype M] [DecidableEq M] (F : CKFam X M)
    {ρ : M → Matrix X X ℂ} (hρ : ∀ m, (ρ m).PosSemidef)
    (m' : M) : (F.step ρ m').PosSemidef :=
  posSemidef_sum _ fun m _ => posSemidef_sum _ fun k _ => by
    split_ifs
    · exact (hρ m).mul_mul_conjTranspose_same _
    · exact PosSemidef.zero

end CKFam

/-! ### Ideal locations of a pure instrument with an environment -/

section Ideal

variable {L R : Type}

open scoped Classical in
/-- **An ideal location of the instrument `G` with an environment, the outcomes reported by
`cl`**: every Kraus operator `k` is the Kraus operator `G (cl k)` of the reported outcome times an
operator `A k` on the environment, and for every outcome the environment operators reporting it
form a trace-preserving family (`KFam.IdealOn` with the labels given). -/
def IdealCM [Fintype R] [DecidableEq R] (G : KFam L) (K : KFam (L × R)) (cl : K.idx → G.idx) :
    Prop :=
  ∃ A : K.idx → Matrix R R ℂ, (∀ k, K.op k = G.op (cl k) ⊗ₖ A k) ∧
    ∀ a, ∑ k with cl k = a, (A k)ᴴ * A k = 1

theorem IdealCM.idealOn [Fintype R] [DecidableEq R] {G : KFam L} {K : KFam (L × R)}
    {cl : K.idx → G.idx} (h : IdealCM G K cl) : KFam.IdealOn G K := by
  obtain ⟨A, hA, hs⟩ := h
  exact ⟨cl, A, hA, hs⟩

/-- The instrument with the identity on the environment is an ideal location of itself. -/
theorem idealCM_extOne [Fintype R] [DecidableEq R] (G : KFam L) :
    IdealCM G (KFam.extOne (R := R) G) id := by
  classical
  refine ⟨fun _ => 1, fun _ => rfl, fun a => ?_⟩
  change ∑ k ∈ univ.filter (fun k : G.idx => k = a), (1 : Matrix R R ℂ)ᴴ * 1 = 1
  have h1 : (univ.filter fun k : G.idx => k = a) = {a} := Finset.ext fun k => by simp
  rw [h1]
  simp

/-- `tr_R ((G ⊗ A) X (G ⊗ A)†) = G tr_R (X (1 ⊗ A† A)) G†`. -/
theorem ptr_kron_conj [Fintype L] [DecidableEq L] [Fintype R]
    (G : Matrix L L ℂ) (A : Matrix R R ℂ) (X : Matrix (L × R) (L × R) ℂ) :
    partialTraceRight ((G ⊗ₖ A) * X * (G ⊗ₖ A)ᴴ) =
      G * partialTraceRight (X * ((1 : Matrix L L ℂ) ⊗ₖ (Aᴴ * A))) * Gᴴ := by
  classical
  have e1 : G ⊗ₖ A = (G ⊗ₖ (1 : Matrix R R ℂ)) * ((1 : Matrix L L ℂ) ⊗ₖ A) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : (G ⊗ₖ A) * X * (G ⊗ₖ A)ᴴ = (G ⊗ₖ (1 : Matrix R R ℂ)) *
      (((1 : Matrix L L ℂ) ⊗ₖ A) * X * ((1 : Matrix L L ℂ) ⊗ₖ A)ᴴ) *
        (Gᴴ ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [e1, conjTranspose_mul, conjTranspose_kronecker G, conjTranspose_one]
    simp only [Matrix.mul_assoc]
  rw [e2, partialTraceRight_kronecker_one_mul_mul,
    HilbertExRec.partialTraceRight_one_kronecker_conj]

open scoped Classical in
/-- **An ideal location acts as its instrument on the register, outcome by outcome**:
`∑_{k ↦ a} tr_R (K_k X K_k†) = G_a tr_R X G_a†`. -/
theorem IdealCM.sum_ptr [Fintype L] [Fintype R] [DecidableEq R] {G : KFam L}
    {K : KFam (L × R)} {cl : K.idx → G.idx} (h : IdealCM G K cl)
    (X : Matrix (L × R) (L × R) ℂ)
    (a : G.idx) :
    ∑ k with cl k = a, partialTraceRight (K.op k * X * (K.op k)ᴴ) =
      G.op a * partialTraceRight X * (G.op a)ᴴ := by
  classical
  obtain ⟨A, hA, hs⟩ := h
  calc ∑ k with cl k = a, partialTraceRight (K.op k * X * (K.op k)ᴴ)
      = ∑ k with cl k = a, G.op a * partialTraceRight (X * ((1 : Matrix L L ℂ) ⊗ₖ
          ((A k)ᴴ * A k))) * (G.op a)ᴴ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hA k, (mem_filter.1 hk).2, ptr_kron_conj]
    _ = G.op a * partialTraceRight (X * ((1 : Matrix L L ℂ) ⊗ₖ
          ∑ k with cl k = a, (A k)ᴴ * A k)) * (G.op a)ᴴ := by
        rw [HilbertExRec.kronecker_sum, Matrix.mul_sum, HilbertExRec.partialTraceRight_sum,
          Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by rw [hs a, one_kronecker_one, Matrix.mul_one]

end Ideal

namespace CKFam

variable {L R Mr M : Type} [Fintype L] [Fintype R] [DecidableEq R] [Fintype Mr]
  [DecidableEq Mr] [Fintype M] [DecidableEq M]

/-- **A step of ideal locations, read on the register and pushed to the memory of the circuit**:
if every branch of `F` is an ideal location of the branch of `G` above it, reporting outcomes
that update the projected memory as `G` does, then the reduced states summed over the fibres of
the projection evolve by `G`. -/
theorem sum_ptr_step (F : CKFam (L × R) Mr) (G : CKFam L M) (proj : Mr → M)
    (cl : ∀ mr, (F.fam mr).idx → (G.fam (proj mr)).idx)
    (hnxt : ∀ mr k, proj (F.nxt mr k) = G.nxt (proj mr) (cl mr k))
    (hid : ∀ mr, IdealCM (G.fam (proj mr)) (F.fam mr) (cl mr))
    (ρ : Mr → Matrix (L × R) (L × R) ℂ) (m' : M) :
    ∑ mr' with proj mr' = m', partialTraceRight (F.step ρ mr') =
      G.step (fun m => ∑ mr with proj mr = m, partialTraceRight (ρ mr)) m' := by
  classical
  have hite : ∀ (c : Prop) [Decidable c] (Z : Matrix (L × R) (L × R) ℂ),
      partialTraceRight (if c then Z else 0) = if c then partialTraceRight Z else 0 := by
    intro c _ Z
    split_ifs
    · rfl
    · exact map_zero (partialTraceRightLM (α := L) (β := R))
  calc ∑ mr' with proj mr' = m', partialTraceRight (F.step ρ mr')
      = ∑ mr, ∑ k, ∑ mr' with proj mr' = m', (if F.nxt mr k = mr' then
          partialTraceRight ((F.fam mr).op k * ρ mr * ((F.fam mr).op k)ᴴ) else 0) := by
        simp only [step, HilbertExRec.partialTraceRight_sum, hite]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun mr _ => Finset.sum_comm
    _ = ∑ mr, ∑ k, (if G.nxt (proj mr) (cl mr k) = m' then
          partialTraceRight ((F.fam mr).op k * ρ mr * ((F.fam mr).op k)ᴴ) else 0) := by
        refine Finset.sum_congr rfl fun mr _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_ite_eq (univ.filter fun mr' => proj mr' = m'), ← hnxt mr k]
        simp only [mem_filter, mem_univ, true_and]
    _ = ∑ mr, ∑ a, (if G.nxt (proj mr) a = m' then
          (G.fam (proj mr)).op a * partialTraceRight (ρ mr) * ((G.fam (proj mr)).op a)ᴴ
            else 0) := by
        refine Finset.sum_congr rfl fun mr _ => ?_
        rw [← Finset.sum_fiberwise univ (cl mr)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← (hid mr).sum_ptr (ρ mr) a]
        split_ifs with h
        · exact Finset.sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2, ite_eq_left h]
        · exact Finset.sum_eq_zero fun k hk => by rw [(mem_filter.1 hk).2, ite_eq_right h]
    _ = _ := by
        simp only [step]
        rw [← Finset.sum_fiberwise univ proj]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hx : ∀ x : (G.fam m).idx, (if G.nxt m x = m' then (G.fam m).op x *
            (∑ mr with proj mr = m, partialTraceRight (ρ mr)) * ((G.fam m).op x)ᴴ else 0) =
            ∑ mr with proj mr = m, (if G.nxt m x = m' then (G.fam m).op x *
              partialTraceRight (ρ mr) * ((G.fam m).op x)ᴴ else 0) := by
          intro x
          split_ifs
          · rw [Matrix.mul_sum, Matrix.sum_mul]
          · simp
        rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_comm]
        refine Finset.sum_congr rfl fun mr hmr => ?_
        obtain rfl := (mem_filter.1 hmr).2
        rfl

end CKFam

/-! ### Circuits with a noiseless classical memory -/

/-- **A circuit with a noiseless classical memory** (Gottesman, Definition 10.1 with item 5). The
locations are `0, 1, …, n + 1` in time order on a register with basis `L` and a classical memory
`M` starting at `m0`. Given the memory `m`, the location `j` applies the pure projective
instrument `o ↦ gate j m o` (outcomes `O j`) and the memory becomes `upd j m o`: classically
controlled gates (`gate j m` depending on `m`, any function of the memory), measurements
(projectors `|o⟩⟨o|`, `upd` recording `o`), preparations (`|0⟩⟨o|`), classical computation
(`upd`). The register starts in `input`; at the end it is read in the computational basis and
`read` is applied to the final memory and the readout. -/
structure CMCircuit (n : ℕ) (L M Out : Type) [Fintype L] [DecidableEq L] where
  /-- The outcomes of each location. -/
  O : Fin (n + 2) → Type
  [instFintypeO : ∀ j, Fintype (O j)]
  [instDecEqO : ∀ j, DecidableEq (O j)]
  /-- The Kraus operator of each outcome, given the memory. -/
  gate : ∀ j, M → O j → Matrix L L ℂ
  /-- Ideal locations are projective instruments. -/
  gate_proj : ∀ j m, (KFam.mk (O j) (gate j m)).IsProj
  /-- The noiseless classical processing of the outcome. -/
  upd : ∀ j, M → O j → M
  /-- The input state. -/
  input : L → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The initial memory. -/
  m0 : M
  /-- The readout: a function of the final memory and the final computational-basis readout. -/
  read : M → L → Out

attribute [instance] CMCircuit.instFintypeO CMCircuit.instDecEqO

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] (C : CMCircuit n L M Out)

/-- The instrument of the location `j` at the memory `m`. -/
def gateK (j : Fin (n + 2)) (m : M) : KFam L :=
  ⟨C.O j, C.gate j m⟩

/-- The ideal location `j` as a memory-controlled instrument. -/
def idealLoc (j : Fin (n + 2)) : CKFam L M :=
  ⟨C.gateK j, C.upd j⟩

/-- The ideal location `t`, extended by the identity after the last location. -/
def idealN (t : ℕ) : CKFam L M :=
  if h : t < n + 2 then C.idealLoc ⟨t, h⟩ else CKFam.one

/-- The input state as a density matrix. -/
def inState : Matrix L L ℂ :=
  vecMulVec C.input (star C.input)

/-- **The ideal classical-quantum state** after the first `t` locations. -/
def idealState [Fintype M] [DecidableEq M] (t : ℕ) : M → Matrix L L ℂ :=
  (CKFam.chain C.idealN 0 t).step (Pi.single C.m0 C.inState)

/-- **The ideal outcome distribution.** -/
def ideal [Fintype M] [DecidableEq M] [DecidableEq Out] (o : Out) : ℝ :=
  ∑ m, ∑ x with C.read m x = o, (C.idealState (n + 2) m x x).re

theorem idealState_succ [Fintype M] [DecidableEq M] (t : ℕ) :
    C.idealState (t + 1) = (C.idealN t).step (C.idealState t) := by
  rw [idealState, CKFam.chain, CKFam.step_comp, zero_add]
  rfl

theorem inState_trace : C.inState.trace = 1 := by
  have h := C.input_norm
  simp only [dotProduct, Pi.star_apply] at h
  simp only [inState, trace, diag_apply, vecMulVec_apply, Pi.star_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **A realization of the noisy circuit confined to the fault path `F`**, with the environment
`R` (Definitions 10.2, 10.3 and 14.1 with a persistent environment and a noiseless classical
memory). The noise keeps classical side information in a realization memory `Mr` projecting onto
the memory of the circuit. At every location and for every realization memory, a family of
Kraus operators on the register and the environment, each reporting an outcome (`outc`) and
writing the realization memory (`nxt`); the memory of the circuit is updated from the reported
outcome by the noiseless processing `upd` of the circuit (`proj_nxt`). Locations outside `F` are
ideal locations of their instruments. -/
structure Realization (R : Type) [Fintype R] [DecidableEq R] (F : Finset (Fin (n + 2))) where
  /-- The realization memory. -/
  Mr : Type
  [instFintypeMr : Fintype Mr]
  [instDecEqMr : DecidableEq Mr]
  /-- Its projection onto the memory of the circuit. -/
  proj : Mr → M
  /-- The initial realization memory. -/
  mr0 : Mr
  proj_mr0 : proj mr0 = C.m0
  /-- The initial state of the environment. -/
  env : Matrix R R ℂ
  env_psd : env.PosSemidef
  env_trace : env.trace = 1
  /-- The memory-controlled instrument applied at each location. -/
  loc : Fin (n + 2) → CKFam (L × R) Mr
  loc_tp : ∀ j, (loc j).IsTP
  /-- The outcome reported by each Kraus operator. -/
  outc : ∀ j mr, ((loc j).fam mr).idx → C.O j
  /-- **The memory of the circuit is updated noiselessly from the reported outcome.** -/
  proj_nxt : ∀ j mr k, proj ((loc j).nxt mr k) = C.upd j (proj mr) (outc j mr k)
  /-- Locations outside the fault path are ideal. -/
  loc_ideal : ∀ j ∉ F, ∀ mr, IdealCM (C.gateK j (proj mr)) ((loc j).fam mr) (outc j mr)

attribute [instance] Realization.instFintypeMr Realization.instDecEqMr

namespace Realization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  (r : C.Realization R F)

/-- The location `t`, extended by the identity after the last location. -/
def locN (t : ℕ) : CKFam (L × R) r.Mr :=
  if h : t < n + 2 then r.loc ⟨t, h⟩ else CKFam.one

theorem isTP_locN (t : ℕ) : (r.locN t).IsTP := by
  unfold locN
  split_ifs
  · exact r.loc_tp _
  · exact CKFam.isTP_one

/-- The initial state of the register and the environment. -/
def initState : Matrix (L × R) (L × R) ℂ :=
  C.inState ⊗ₖ r.env

/-- **The classical-quantum state** after the first `t` locations: for every realization memory,
the unnormalized state of the register and the environment. -/
def state (t : ℕ) : r.Mr → Matrix (L × R) (L × R) ℂ :=
  (CKFam.chain r.locN 0 t).step (Pi.single r.mr0 r.initState)

/-- **The outcome distribution of the realization.** -/
def out [DecidableEq Out] (o : Out) : ℝ :=
  ∑ mr, ∑ x with C.read (r.proj mr) x = o, ∑ e, (r.state (n + 2) mr (x, e) (x, e)).re

theorem state_succ (t : ℕ) : r.state (t + 1) = (r.locN t).step (r.state t) := by
  rw [state, CKFam.chain, CKFam.step_comp, zero_add]
  rfl

theorem posSemidef_state (t : ℕ) (mr : r.Mr) : (r.state t mr).PosSemidef := by
  induction t generalizing mr with
  | zero =>
    change ((CKFam.one : CKFam (L × R) r.Mr).step _ mr).PosSemidef
    rw [CKFam.step_one]
    by_cases h : mr = r.mr0
    · subst h
      rw [Pi.single_eq_same]
      exact (posSemidef_vecMulVec_self_star _).kronecker r.env_psd
    · rw [Pi.single_eq_of_ne h]
      exact PosSemidef.zero
  | succ t ih =>
    rw [state_succ]
    exact CKFam.posSemidef_step _ ih mr

theorem sum_trace_state (t : ℕ) : ∑ mr, (r.state t mr).trace = 1 := by
  induction t with
  | zero =>
    change ∑ mr, ((CKFam.one : CKFam (L × R) r.Mr).step _ mr).trace = 1
    rw [CKFam.step_one]
    rw [Finset.sum_eq_single r.mr0 (fun mr _ h => by rw [Pi.single_eq_of_ne h, trace_zero])
      (fun h => absurd (mem_univ _) h), Pi.single_eq_same, initState, trace_kronecker,
      C.inState_trace, r.env_trace, mul_one]
  | succ t ih =>
    rw [state_succ, CKFam.sum_trace_step (r.isTP_locN t), ih]

theorem isProbDist_out [Fintype Out] [DecidableEq Out] : IsProbDist r.out where
  nonneg o := sum_nonneg fun mr _ => sum_nonneg fun x _ => sum_nonneg fun e _ =>
    (Complex.le_def.mp (r.posSemidef_state (n + 2) mr).diag_nonneg).1
  sum_eq_one := by
    unfold out
    rw [Finset.sum_comm]
    calc ∑ mr, ∑ o, ∑ x with C.read (r.proj mr) x = o,
          ∑ e, (r.state (n + 2) mr (x, e) (x, e)).re
        = ∑ mr, ∑ x, ∑ e, (r.state (n + 2) mr (x, e) (x, e)).re := by
          refine Finset.sum_congr rfl fun mr _ => ?_
          exact Finset.sum_fiberwise_of_maps_to (g := C.read (r.proj mr))
            (fun _ _ => mem_univ _) _
      _ = (∑ mr, (r.state (n + 2) mr).trace).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun mr _ => ?_
          rw [trace, Complex.re_sum, Fintype.sum_prod_type]
          rfl
      _ = 1 := by rw [r.sum_trace_state, Complex.one_re]

/-- **Without faults, the reduced states on the register, summed over the realization memories
above a memory value, are the ideal state.** -/
theorem ptr_state_of_empty [Fintype M] [DecidableEq M] (r : C.Realization R ∅) :
    ∀ t m, ∑ mr with r.proj mr = m, partialTraceRight (r.state t mr) = C.idealState t m
  | 0, m => by
    change ∑ mr with r.proj mr = m, partialTraceRight
      ((CKFam.one : CKFam (L × R) r.Mr).step _ mr) = (CKFam.one : CKFam L M).step _ m
    rw [CKFam.step_one, CKFam.step_one]
    by_cases hm : C.m0 = m
    · subst hm
      rw [Finset.sum_eq_single r.mr0 (fun mr _ h => by
          rw [Pi.single_eq_of_ne h]; exact map_zero (partialTraceRightLM (α := L) (β := R)))
        (fun h => absurd (by simp [r.proj_mr0]) h), Pi.single_eq_same, Pi.single_eq_same,
        initState, partialTraceRight_kronecker, r.env_trace, one_smul]
    · rw [Pi.single_eq_of_ne (Ne.symm hm)]
      refine Finset.sum_eq_zero fun mr hmr => ?_
      have hne : mr ≠ r.mr0 := fun h => hm (by rw [← r.proj_mr0, ← h, (mem_filter.1 hmr).2])
      rw [Pi.single_eq_of_ne hne]
      exact map_zero (partialTraceRightLM (α := L) (β := R))
  | t + 1, m => by
    rw [state, C.idealState_succ]
    have ih : (fun m => ∑ mr with r.proj mr = m, partialTraceRight (r.state t mr)) =
        C.idealState t := funext (ptr_state_of_empty r t)
    by_cases ht : t < n + 2
    · have hl : r.locN t = r.loc ⟨t, ht⟩ := dite_eq_left ht
      have hg : C.idealN t = C.idealLoc ⟨t, ht⟩ := dite_eq_left ht
      rw [CKFam.chain, CKFam.step_comp, zero_add, ← state, hl, hg, ← ih]
      exact CKFam.sum_ptr_step _ (C.idealLoc ⟨t, ht⟩) r.proj (r.outc ⟨t, ht⟩)
        (r.proj_nxt ⟨t, ht⟩) (r.loc_ideal ⟨t, ht⟩ (Finset.notMem_empty _)) _ m
    · have hl : r.locN t = CKFam.one := dite_eq_right ht
      have hg : C.idealN t = CKFam.one := dite_eq_right ht
      rw [CKFam.chain, CKFam.step_comp, zero_add, ← state, hl, hg, CKFam.step_one,
        CKFam.step_one, ← ih]

/-- **Without faults the realization has the ideal outcome distribution.** -/
theorem out_eq_ideal_of_empty [Fintype M] [DecidableEq M] [DecidableEq Out]
    (r : C.Realization R ∅) : r.out = C.ideal := by
  funext o
  unfold out ideal
  rw [← Finset.sum_fiberwise univ r.proj]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← r.ptr_state_of_empty (n + 2) m]
  calc ∑ mr with r.proj mr = m, ∑ x with C.read (r.proj mr) x = o,
        ∑ e, (r.state (n + 2) mr (x, e) (x, e)).re
      = ∑ mr with r.proj mr = m, ∑ x with C.read m x = o,
          (partialTraceRight (r.state (n + 2) mr) x x).re := by
        refine Finset.sum_congr rfl fun mr hmr => ?_
        rw [(mem_filter.1 hmr).2]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [partialTraceRight_apply, Complex.re_sum]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.sum_apply, Complex.re_sum]

end Realization

/-- **A fault-free realization**: the memory of the circuit as realization memory, the
environment in a pure state, untouched. -/
def trivialRealization [Fintype M] [DecidableEq M] (R : Type) [Fintype R] [DecidableEq R]
    (e₀ : R) : C.Realization R ∅ where
  Mr := M
  proj := id
  mr0 := C.m0
  proj_mr0 := rfl
  env := vecMulVec (Pi.single e₀ 1) (star (Pi.single e₀ 1))
  env_psd := posSemidef_vecMulVec_self_star _
  env_trace := by simp [trace, vecMulVec_apply, Pi.single_apply]
  loc j := ⟨fun m => KFam.extOne (C.gateK j m), C.upd j⟩
  loc_tp j m := (KFam.idealOn_extOne _).isTP (C.gate_proj j m).tp
  outc _ _ o := o
  proj_nxt _ _ _ := rfl
  loc_ideal j _ m := idealCM_extOne _

theorem isProbDist_ideal [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out] :
    IsProbDist C.ideal := by
  have h := (C.trivialRealization Unit ()).isProbDist_out
  rwa [Realization.out_eq_ideal_of_empty] at h

/-! ### Block-local faults -/

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B)

/-- The Kraus operators of the ideal instruments act on the blocks of their locations, whatever
the memory. -/
def GateLocal : Prop :=
  ∀ j m o, ManyBody.IsSupportedOn (X := fun _ : B => Lb) (C.gate j m o) (blk j)

/-- **A realization with block-local faults**: every location, faulty or not, acts only on its
blocks and their environments, for every realization memory. -/
structure LocalRealization (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (F : Finset (Fin (n + 2))) extends C.Realization (B → Eb) F where
  /-- Every location acts on its blocks and their environments only. -/
  loc_local : ∀ j mr k, HilbertMB.IsBlockLocal (((loc j).fam mr).op k) (blk j)

/-- **A realization with block-local faults and an environment of any type.** -/
structure AnyLocalRealization (F : Finset (Fin (n + 2))) : Type 1 where
  /-- The environment of a block. -/
  Eb : Type
  [instFintype : Fintype Eb]
  [instDecEq : DecidableEq Eb]
  /-- The realization. -/
  real : C.LocalRealization blk Eb F

attribute [instance] AnyLocalRealization.instFintype AnyLocalRealization.instDecEq

/-- **The noisy circuit with a noiseless classical memory and block-local faults**, with
environments and realization memories of any type, as a `NoisyCircuit`. -/
noncomputable def noisyLocalAny [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out] :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  Real F := C.AnyLocalRealization blk F
  out r := r.real.toRealization.out
  ideal := C.ideal
  isProbDist_out r := r.real.toRealization.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.real.toRealization.out_eq_ideal_of_empty

variable {C blk}

/-- **Fault-free realizations with block-local faults exist** when the ideal instruments act on
the blocks of their locations. -/
def trivialLocalRealization [Fintype M] [DecidableEq M] (hgate : C.GateLocal blk) (Eb : Type)
    [Fintype Eb] [DecidableEq Eb]
    (e₀ : B → Eb) : C.LocalRealization blk Eb ∅ :=
  { C.trivialRealization (B → Eb) e₀ with
    loc_local := fun j m o =>
      HilbertMB.isBlockLocal_kronecker (hgate j m o) (ManyBody.isSupportedOn_one _) }

end Local

end CMCircuit

end HilbertStrip

/-! ### One level of a tower, and the multi-level threshold -/

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype M]
  [DecidableEq M] {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

/-- **One level of a tower of circuits with a noiseless classical memory** (Gottesman,
Section 14.3 and Definition 10.5): the locations of `C'` are locations of an `FT(C)` laid out by
`Λ` (`e`, injective), and every realization of `C'` with block-local faults confined to `F'` has
the outcome distribution of a realization of `C` with block-local faults confined to the bad
locations of `F'` (Procedure 14.1 for at most `t` faults per exRec). -/
structure CMLevel {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] [Fintype M'] [DecidableEq M'] (C' : CMCircuit n' (B' → Lb') M' Out)
    (blk' : Fin (n' + 2) → Finset B') (C : CMCircuit n (B → Lb) M Out) (Λ : Layout n B Lk)
    (t : ℕ) (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- Lemma 14.5 into block-local noise. -/
  sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyLocalRealization blk' F'),
    ∃ r0 : C.AnyLocalRealization Λ.blk
      (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map e)),
      r0.real.toRealization.out = r.real.toRealization.out

namespace CMLevel

variable {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M'] {C' : CMCircuit n' (B' → Lb') M' Out}
  {blk' : Fin (n' + 2) → Finset B'} {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {t : ℕ}

/-- The locations of `C'` in the exRec of the location `j` of `C`. -/
def exRecPre (H : CMLevel C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => H.e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false

omit [Fintype Out] [Fintype M] [DecidableEq M] in
theorem card_exRecPre_le (H : CMLevel C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    #(H.exRecPre j) ≤ #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  card_le_card_of_injOn H.e (fun _ hx => (mem_filter.1 hx).2) H.e.injective.injOn

/-- **The level reduction of one level of a tower with noiseless classical memory** (Gottesman,
Lemma 14.5, Theorem 14.6, Procedure 14.1). -/
noncomputable def levelReduction (H : CMLevel C' blk' C Λ t Le Lg) :
    LevelReduction (C'.noisyLocalAny blk') (C.noisyLocalAny Λ.blk) where
  bad F' := Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map H.e)
  malignant j := (H.exRecPre j).powersetCard (t + 1)
  sim r := H.sim r
  exists_disjoint_witness F' := by
    obtain ⟨g, hg, hd⟩ := Λ.W.exists_disjoint_witness_full (Le := Le) (Lg := fun _ => Lg)
      (t := t) (F'.map H.e)
    refine ⟨fun j => F'.filter fun x => H.e x ∈ g j, fun j hj => ⟨?_, filter_subset _ _⟩,
      fun j hj j' hj' hne => ?_⟩
    · obtain ⟨hgm, hgs⟩ := hg j hj
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hgm
      have hmap : (F'.filter fun x => H.e x ∈ g j).map H.e = g j := by
        ext y
        simp only [mem_map, mem_filter]
        constructor
        · rintro ⟨x, ⟨-, hx⟩, rfl⟩
          exact hx
        · intro hy
          obtain ⟨x, hx, rfl⟩ := mem_map.1 (hgs hy)
          exact ⟨x, ⟨hx, hy⟩, rfl⟩
      refine mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
      · exact mem_filter.2 ⟨mem_univ _, hsub (mem_filter.1 hx).2⟩
      · rw [← card_map H.e, hmap, hcard]
    · rw [disjoint_left]
      intro x hx hx'
      exact disjoint_left.1 (hd j hj j' hj' hne) (mem_filter.1 hx).2 (mem_filter.1 hx').2

theorem malignant_subset (H : CMLevel C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    H.levelReduction.malignant j ⊆ (H.exRecPre j).powersetCard (t + 1) :=
  subset_rfl

omit [DecidableEq Lk] in
/-- **One level of the threshold theorem with noiseless classical memory** (Gottesman,
Theorem 14.6, eq. (14.49)). -/
theorem levelReduces (H : CMLevel C' blk' C Λ t Le Lg) {A : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (C'.noisyLocalAny blk') (C.noisyLocalAny Λ.blk) q
      (A.choose (t + 1) * q ^ (t + 1)) := by
  classical
  exact H.levelReduction.levelReduces_choose H.exRecPre H.malignant_subset
    (fun j => (H.card_exRecPre_le j).trans (hA j)) hq

end CMLevel

end Level

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb M Lk Le Lg : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, DecidableEq (Lk k)]

omit [∀ k, DecidableEq (Lk k)] in
/-- **Theorem 10.4 for circuits with noiseless classical memory and arbitrary classical control
under arbitrary block-local CP faults, multi-level, from one-level compilation data** (Gottesman,
Theorem 10.4 with Definition 10.1 item 5, Definitions 10.2, 10.3, Theorem 14.7 and
eq. (14.50)). -/
theorem toleratesRate_cmTower (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {t : ℕ}
    (H : ∀ k, CMLevel (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate (A.choose (t + 1)) t) :
    ToleratesRate I (fun k => (C k).noisyLocalAny (Λ k).blk) p := by
  classical
  exact toleratesRate_of_lt_thresholdRate _ (fun k => (H k).levelReduction) ht hAt
    (fun k => (H k).exRecPre) (fun k => (H k).malignant_subset)
    (fun k j => ((H k).card_exRecPre_le j).trans (hA k j)) hp0 hp

omit [∀ k, DecidableEq (Lk k)] in
/-- **The accuracy of the level `l`** of a tower with noiseless classical memory under arbitrary
block-local CP faults below the threshold (Gottesman, Theorem 14.7, eq. (14.57)). -/
theorem statDist_le_cmTower (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {t : ℕ}
    (H : ∀ k, CMLevel (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ thresholdRate (A.choose (t + 1)) t) (l : ℕ)
    (ν : AdvNoise ((C l).noisyLocalAny (Λ l).blk) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (C 0).ideal ≤ (n 0 + 2 : ℕ) *
      (thresholdRate (A.choose (t + 1)) t * (p / thresholdRate (A.choose (t + 1)) t) ^
        ((t + 1) ^ l)) := by
  classical
  have h := tvDist_le_thresholdRate_pow_of_exRecs (fun k => (C k).noisyLocalAny (Λ k).blk)
    (fun k => (H k).levelReduction) ht hAt (fun k => (H k).exRecPre)
    (fun k => (H k).malignant_subset) (fun k j => ((H k).card_exRecPre_le j).trans (hA k j))
    hp0 hp l ν hν
  rw [Fintype.card_fin] at h
  exact h

end Tower

end HilbertMB
