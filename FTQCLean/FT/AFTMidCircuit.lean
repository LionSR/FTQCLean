/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTTransversalSpread
import FTQCLean.FT.AFTStabStages

/-!
# Transversal circuits with mid-circuit transversal measurements and fresh blocks

Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy* and SI Theorem 10 with
feed-forward: a logical circuit measures some blocks transversally at an intermediate time while
the other blocks continue, and prepares fresh blocks later; stage `j` of the decoder decodes the
record available when the `j`-th logical measurement is made. Here such a circuit is modelled in
the frame (sector) picture of `FT/AFTTransversalSpread.lean`, which is also the virtual sector of
the joint-frame circuits of `FT/AFTJoint.lean` (blocks `(b, false)` for the `X` errors of block
`b`, `(b, true)` for its `Z` errors).

## The model

A **schedule** (`AFT.MidSchedule`) fixes the number `T` of layers, the checks and logical
representatives, and for every block `b` its **lifetime**: the block is prepared before round
`birth b` (in the basis of the sector unless `frameBlk b`, in which case its first errors are
frame variables), undergoes the rounds `birth b, …, death b` of syndrome extraction, and is
measured transversally right after round `death b` (in the basis of the sector if `measBlk b`).
The **layers** `lay : Fin T → Matrix β β F2` act on the error vectors between rounds `n` and
`n + 1`; a layer acts only on blocks alive across it (`AFT.MidSchedule.IsLive`).

* Faults (`Mech`, the same index set as the sector circuit of the schedule): a data error on qubit
  `q` of block `b` in slot `u` (before round `u`; slot `death b + 1` is before the measurement),
  and a readout flip of check `j` of block `b` in round `n`. Only those inside the lifetime of the
  block act (`AFT.MidSchedule.mask`); the others are fault locations of the index set that the
  circuit does not have and that flip nothing.
* Records: the outcomes of the rounds and the transversal measurement of every block.
* **The record of stage `τ`** (`AFT.MidSchedule.faultFunAt`): the rounds `n ≤ τ` and the
  transversal measurements of the blocks with `death b ≤ τ`, the record available right after the
  measurements following round `τ`. The full record is the record of stage `T`.
* **The detectors of stage `τ`** (`AFT.MidSchedule.ActiveAt`): the first round of a block not
  prepared with frame variables, the comparison of each later round with the previous one carried
  by the layer, and the comparison of the transversal measurement with the last round on the
  measured blocks, restricted to those computable from the record of stage `τ`.
* Outputs of stage `τ`: `logical ℓ · y_b` for the measured blocks with `death b ≤ τ`.

## Main results

* `AFT.MidSchedule.recordModelAt`: the record model of stage `τ`.
* `AFT.MidSchedule.detFunAt_faultFunAt`: the detectors flipped by a fault configuration.
* `AFT.MidSchedule.dist_spread_at`: **the transversal distance property at every stage**: every
  logical fault configuration of the decoding problem of stage `τ` has weight at least `d`.
* `AFT.MidSchedule.degree_le_at`: the adjacency degree of every stage is at most
  `(r + a) · max c (a + 1)`.
* `AFT.MidSchedule.isTruncation_at`: the stage-`τ` model, with outputs listed by `sel`, is the
  truncation of the full model at stage `j` when the first `j` listed outputs are measured by `τ`.
* `AFT.MidSchedule.stageModel_eq_of_lay`: the stage-`τ` model depends only on the layers
  `n ≤ τ`.

**Scope restriction (frame model, noise model):** the record model is the frame (sector) model:
the fault-free reference record is `0` and the frame variables flip the records linearly, as for
`AFT.SectorCircuit.recordModel`; its identification with the Born rule of a stabilizer simulation
of the circuit with mid-circuit measurements is not derived here. The noise model is that of
`FT/AFTJoint.lean` (single-qubit faults between layers, readout flips, ideal syndrome extraction).
See `docs/paper-gaps/zhou_aft_adaptivity.tex` and `docs/paper-gaps/zhou_aft_frame_model.tex`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

/-- **The schedule of a transversal circuit with mid-circuit measurements** (Zhou et al.,
arXiv:2406.17653v2, SI Definition *decoding strategy*, logical measurements at intermediate
times): `T` layers, checks and logical representatives of the sector, and for every block its
preparation basis, its measurement basis and its lifetime `birth b ≤ death b ≤ T` (rounds
`birth b, …, death b`, transversal measurement right after round `death b`). -/
structure MidSchedule (β ι κ Lg : Type*) where
  /-- The number of layers; the rounds are `0, …, T`. -/
  T : ℕ
  /-- The checks detecting the errors of the sector. -/
  check : Matrix κ ι F2
  /-- The logical representatives read by the transversal measurements. -/
  logical : Matrix Lg ι F2
  /-- The blocks prepared in the other basis, whose first errors are frame variables. -/
  frameBlk : β → Bool
  /-- The blocks measured in the basis of the sector. -/
  measBlk : β → Bool
  /-- The first round of the block; it is prepared right before it. -/
  birth : β → ℕ
  /-- The last round of the block; it is measured transversally right after it. -/
  death : β → ℕ
  /-- A block lives at least one round. -/
  birth_le_death : ∀ b, birth b ≤ death b
  /-- Every block is measured by the end of the circuit. -/
  death_le : ∀ b, death b ≤ T

namespace MidSchedule

variable {β ι κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] (S : MidSchedule β ι κ Lg)

/-- **The sector circuit of the schedule** with the layers `lay`, every block alive throughout:
its error propagation is the one of the circuit (SI Lemma *transversal*); the schedule only masks
the faults outside the lifetimes and selects records and detectors. -/
abbrev sector (lay : Fin S.T → Matrix β β F2) : SectorCircuit β ι κ Lg where
  T := S.T
  layer := lay
  check := S.check
  logical := S.logical
  frameBlk _ := false
  measBlk _ := true

/-- The fault mechanisms: data errors in slots `0, …, T + 1`, readout flips in rounds
`0, …, T`. (2406.17653 SI §B) -/
abbrev Mech := (Fin (S.T + 2) × β × ι) ⊕ (Fin (S.T + 1) × β × κ)

/-- The records: the round outcomes and the transversal measurements. (2406.17653 SI §B) -/
abbrev Meas := (Fin (S.T + 1) × β × κ) ⊕ (β × ι)

/-- The detectors: one per time `0, …, T + 1`, block and check. (2406.17653 SI §B) -/
abbrev Det := Fin (S.T + 2) × β × κ

/-- The frame variables: an error of the sector on a qubit of a frame block at its preparation.
(2406.17653 SI, frame operators) -/
abbrev Frame := {b : β // S.frameBlk b = true} × ι

/-- **Layers act only on living blocks** (2406.17653, transversal realization): layer `n` (between
rounds `n` and `n + 1`) differs from the identity only on blocks alive in both rounds. -/
def IsLive (lay : Fin S.T → Matrix β β F2) : Prop :=
  ∀ (n : Fin S.T) (b c : β), lay n b c ≠ (1 : Matrix β β F2) b c →
    (S.birth b ≤ n ∧ (n : ℕ) < S.death b) ∧ (S.birth c ≤ n ∧ (n : ℕ) < S.death c)

/-- A fault acts only inside the lifetime of its block: data slots `birth b, …, death b + 1`,
readout rounds `birth b, …, death b`. (2406.17653 SI §B) -/
def LiveMech : S.Mech → Prop
  | .inl p => S.birth p.2.1 ≤ p.1 ∧ (p.1 : ℕ) ≤ S.death p.2.1 + 1
  | .inr p => S.birth p.2.1 ≤ p.1 ∧ (p.1 : ℕ) ≤ S.death p.2.1

instance : DecidablePred S.LiveMech := fun μ => by
  rcases μ with p | p <;> unfold LiveMech <;> infer_instance

/-- **The faults that act**: the fault configuration restricted to the lifetimes.
(2406.17653 SI §B) -/
def mask : (S.Mech → F2) →ₗ[F2] (S.Mech → F2) where
  toFun f μ := if S.LiveMech μ then f μ else 0
  map_add' f f' := by funext μ; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a f := by funext μ; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- The syndrome of a block vector. (2406.17653 SI §B) -/
def syn (x : Matrix β ι F2) : Matrix β κ F2 :=
  x * S.checkᵀ

variable (lay : Fin S.T → Matrix β β F2)

@[simp] theorem sector_T : (S.sector lay).T = S.T := rfl
@[simp] theorem sector_check : (S.sector lay).check = S.check := rfl
@[simp] theorem sector_logical : (S.sector lay).logical = S.logical := rfl

theorem sector_syn (x : Matrix β ι F2) : (S.sector lay).syn x = S.syn x := rfl

theorem xErr_add' (f f' : S.Mech → F2) (n : ℕ) :
    (S.sector lay).xErr (f + f') n = (S.sector lay).xErr f n + (S.sector lay).xErr f' n :=
  (S.sector lay).xErr_add f f' n

theorem roErr_add' (f f' : S.Mech → F2) (n : ℕ) :
    (S.sector lay).roErr (f + f') n = (S.sector lay).roErr f n + (S.sector lay).roErr f' n :=
  (S.sector lay).roErr_add f f' n

theorem xErr_smul' (a : F2) (f : S.Mech → F2) (n : ℕ) :
    (S.sector lay).xErr (a • f) n = a • (S.sector lay).xErr f n :=
  (S.sector lay).xErr_smul a f n

theorem roErr_smul' (a : F2) (f : S.Mech → F2) (n : ℕ) :
    (S.sector lay).roErr (a • f) n = a • (S.sector lay).roErr f n :=
  (S.sector lay).roErr_smul a f n

/-- **The record of stage `τ`** for a fault configuration (module docstring): the rounds `n ≤ τ`
inside the lifetimes and the transversal measurements of the blocks with `death b ≤ τ`; the faults
outside the lifetimes do not act. -/
def faultFunAt (τ : ℕ) (f : S.Mech → F2) : S.Meas → F2 :=
  Sum.elim
    (fun p => if (p.1 : ℕ) ≤ τ ∧ S.birth p.2.1 ≤ p.1 ∧ (p.1 : ℕ) ≤ S.death p.2.1 then
      (S.syn ((S.sector lay).xErr (S.mask f) p.1) + (S.sector lay).roErr (S.mask f) p.1)
        p.2.1 p.2.2 else 0)
    (fun p => if S.death p.1 ≤ τ then
      (S.sector lay).xErr (S.mask f) (S.death p.1 + 1) p.1 p.2 else 0)

/-- `faultFunAt` as a linear map. (2406.17653 SI §B) -/
def faultLinAt (τ : ℕ) : (S.Mech → F2) →ₗ[F2] (S.Meas → F2) where
  toFun := S.faultFunAt lay τ
  map_add' f f' := by
    funext m
    rcases m with p | p
    · simp only [faultFunAt, Sum.elim_inl, Pi.add_apply]
      rw [map_add, xErr_add', roErr_add']
      split_ifs
      · simp only [syn, Matrix.add_mul, Matrix.add_apply]; ring
      · simp
    · simp only [faultFunAt, Sum.elim_inr, Pi.add_apply]
      rw [map_add, xErr_add']
      split_ifs
      · rfl
      · simp
  map_smul' a f := by
    funext m
    rcases m with p | p
    · simp only [faultFunAt, Sum.elim_inl, Pi.smul_apply, RingHom.id_apply]
      rw [map_smul, xErr_smul', roErr_smul']
      split_ifs
      · simp only [syn, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      · simp
    · simp only [faultFunAt, Sum.elim_inr, Pi.smul_apply, RingHom.id_apply]
      rw [map_smul, xErr_smul']
      split_ifs
      · rfl
      · simp

/-- The syndrome at time `u` read off the record, block by block: the outcomes of round `u`, or,
at `u = death b + 1`, the checks recomputed from the transversal measurement of block `b`.
(2406.17653 SI §B) -/
def vsynAt (z : S.Meas → F2) (u : ℕ) : Matrix β κ F2 := fun b j =>
  if u = S.death b + 1 then S.syn (Matrix.of fun b q => z (.inr (b, q))) b j
  else if h : u < S.T + 1 then z (.inl (⟨u, h⟩, b, j)) else 0

/-- **The detector at time `u` on block `b` exists at stage `τ`** (module docstring): inside the
lifetime, not at the preparation of a frame block, at the measurement only for a measured block,
and computable from the record of stage `τ`. -/
def ActiveAt (τ u : ℕ) (b : β) : Prop :=
  S.birth b ≤ u ∧ u ≤ S.death b + 1 ∧ (u = S.birth b → S.frameBlk b = false) ∧
    (u = S.death b + 1 → S.measBlk b = true) ∧ (u ≤ τ ∨ (u = τ + 1 ∧ S.death b = τ))

instance (τ u : ℕ) (b : β) : Decidable (S.ActiveAt τ u b) := by
  unfold ActiveAt; infer_instance

/-- The detectors of stage `τ` as parities of the record. (2406.17653 SI §B) -/
def detFunAt (τ : ℕ) (z : S.Meas → F2) : S.Det → F2 := fun d =>
  if S.ActiveAt τ d.1 d.2.1 then
    (S.vsynAt z d.1 + if d.1.val = 0 then 0 else (S.sector lay).lay (d.1.val - 1) *
      S.vsynAt z (d.1.val - 1)) d.2.1 d.2.2
  else 0

theorem vsynAt_add (z z' : S.Meas → F2) (u : ℕ) :
    S.vsynAt (z + z') u = S.vsynAt z u + S.vsynAt z' u := by
  funext b j
  simp only [vsynAt, Matrix.add_apply, Pi.add_apply, syn, Matrix.mul_apply, Matrix.of_apply,
    add_mul, Finset.sum_add_distrib]
  split_ifs <;> simp

theorem vsynAt_smul (a : F2) (z : S.Meas → F2) (u : ℕ) :
    S.vsynAt (a • z) u = a • S.vsynAt z u := by
  funext b j
  simp only [vsynAt, Matrix.smul_apply, Pi.smul_apply, syn, Matrix.mul_apply, Matrix.of_apply,
    smul_eq_mul, mul_assoc]
  split_ifs <;> simp [Finset.mul_sum]

/-- `detFunAt` as a linear map. (2406.17653 SI §B) -/
def detLinAt (τ : ℕ) : (S.Meas → F2) →ₗ[F2] (S.Det → F2) where
  toFun := S.detFunAt lay τ
  map_add' z z' := by
    funext d
    simp only [detFunAt, S.vsynAt_add, Pi.add_apply]
    split_ifs <;> simp [Matrix.mul_add, add_add_add_comm]
  map_smul' a z := by
    funext d
    simp only [detFunAt, S.vsynAt_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [Matrix.mul_smul, smul_eq_mul, mul_add]

/-- The outputs of stage `τ`: `logical ℓ · y_b` on the measured blocks with `death b ≤ τ`.
(2406.17653 SI §B) -/
def outLinAt (τ : ℕ) : (S.Meas → F2) →ₗ[F2] (β × Lg → F2) where
  toFun z o := if S.measBlk o.1 = true ∧ S.death o.1 ≤ τ then
    ∑ q, S.logical o.2 q * z (.inr (o.1, q)) else 0
  map_add' z z' := by
    funext o
    simp only [Pi.add_apply]
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' a z := by
    funext o
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

/-- The fault configuration of a frame configuration: errors at the preparation of the frame
blocks. (2406.17653 SI, frame operators) -/
def frameEmbed : (S.Frame → F2) →ₗ[F2] (S.Mech → F2) where
  toFun g := Sum.elim
    (fun p => if h : (p.1 : ℕ) = S.birth p.2.1 ∧ S.frameBlk p.2.1 = true then
      g (⟨p.2.1, h.2⟩, p.2.2) else 0)
    (fun _ => 0)
  map_add' g g' := by
    funext μ
    rcases μ with p | p <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply] <;>
      (try split_ifs) <;> simp
  map_smul' a g := by
    funext μ
    rcases μ with p | p <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] <;>
      (try split_ifs) <;> simp

/-! ### Layers and masks -/

variable {S lay}

/-- A layer is the identity on the row of a block not alive across it. (2406.17653 SI §B) -/
theorem lay_apply_of_not_step_left (hL : S.IsLive lay) {n : ℕ} {b : β}
    (hb : ¬ (S.birth b ≤ n ∧ n < S.death b)) (c : β) :
    (S.sector lay).lay n b c = (1 : Matrix β β F2) b c := by
  unfold SectorCircuit.lay
  split_ifs with h
  · by_contra hne
    exact hb (hL ⟨n, h⟩ b c hne).1
  · rfl

/-- A layer is the identity on the column of a block not alive across it. (2406.17653 SI §B) -/
theorem lay_apply_of_not_step_right (hL : S.IsLive lay) {n : ℕ} {c : β}
    (hc : ¬ (S.birth c ≤ n ∧ n < S.death c)) (b : β) :
    (S.sector lay).lay n b c = (1 : Matrix β β F2) b c := by
  unfold SectorCircuit.lay
  split_ifs with h
  · by_contra hne
    exact hc (hL ⟨n, h⟩ b c hne).2
  · rfl

/-- A nonzero entry of a layer joins two blocks alive across it, or is a diagonal entry.
(2406.17653 SI §B) -/
theorem lay_ne_zero (hL : S.IsLive lay) {n : ℕ} {b c : β} (h : (S.sector lay).lay n b c ≠ 0) :
    c = b ∨ (S.birth c ≤ n ∧ n < S.death c) := by
  by_cases hc : S.birth c ≤ n ∧ n < S.death c
  · exact Or.inr hc
  · rw [lay_apply_of_not_step_right hL hc, Matrix.one_apply] at h
    split_ifs at h with hbc
    · exact Or.inl hbc.symm
    · exact absurd rfl h

/-- On the row of a block not alive across it, a layer acts as the identity. (2406.17653 SI §B) -/
theorem lay_mul_apply_of_not_step {γ : Type*} (hL : S.IsLive lay) {n : ℕ} {b : β}
    (hb : ¬ (S.birth b ≤ n ∧ n < S.death b)) (M : Matrix β γ F2) (j : γ) :
    ((S.sector lay).lay n * M) b j = M b j := by
  rw [Matrix.mul_apply]
  simp_rw [lay_apply_of_not_step_left hL hb, Matrix.one_apply]
  simp

variable (S lay)

/-- The data errors that act. (2406.17653 SI §B) -/
theorem dataErr_mask (f : S.Mech → F2) (n : ℕ) (b : β) (q : ι) :
    (S.sector lay).dataErr (S.mask f) n b q =
      if S.birth b ≤ n ∧ n ≤ S.death b + 1 then (S.sector lay).dataErr f n b q else 0 := by
  simp only [SectorCircuit.dataErr, mask, LinearMap.coe_mk, AddHom.coe_mk, LiveMech]
  split_ifs <;> simp_all

/-- The readout flips that act. (2406.17653 SI §B) -/
theorem roErr_mask (f : S.Mech → F2) (n : ℕ) (b : β) (j : κ) :
    (S.sector lay).roErr (S.mask f) n b j =
      if S.birth b ≤ n ∧ n ≤ S.death b then (S.sector lay).roErr f n b j else 0 := by
  simp only [SectorCircuit.roErr, mask, LinearMap.coe_mk, AddHom.coe_mk, LiveMech]
  split_ifs <;> simp_all

variable {S lay}

/-- **No errors before the preparation**: the errors of a block vanish before its first round.
(2406.17653 SI §B) -/
theorem xErr_mask_of_lt_birth (hL : S.IsLive lay) (f : S.Mech → F2) {b : β} :
    ∀ n, n < S.birth b → (S.sector lay).xErr (S.mask f) n b = 0 := by
  intro n
  induction n with
  | zero =>
    intro hn
    funext q
    change (S.sector lay).dataErr (S.mask f) 0 b q = 0
    rw [dataErr_mask, ite_eq_right (by omega)]
  | succ n ih =>
    intro hn
    funext q
    change ((S.sector lay).lay n * (S.sector lay).xErr (S.mask f) n +
      (S.sector lay).dataErr (S.mask f) (n + 1)) b q = 0
    rw [Matrix.add_apply, lay_mul_apply_of_not_step hL (by omega), ih (by omega),
      dataErr_mask, ite_eq_right (by omega)]
    simp

/-- **The errors of a measured block are frozen**: after the transversal measurement no fault
acts on the block and no layer touches it. (2406.17653 SI §B) -/
theorem xErr_mask_frozen (hL : S.IsLive lay) (f : S.Mech → F2) (b : β) :
    ∀ k, (S.sector lay).xErr (S.mask f) (S.death b + 1 + k) b =
      (S.sector lay).xErr (S.mask f) (S.death b + 1) b := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext q
    change ((S.sector lay).lay (S.death b + 1 + k) * (S.sector lay).xErr (S.mask f)
      (S.death b + 1 + k) + (S.sector lay).dataErr (S.mask f) (S.death b + 1 + k + 1)) b q = _
    rw [Matrix.add_apply, lay_mul_apply_of_not_step hL (by omega), ih, dataErr_mask,
      ite_eq_right (by omega), add_zero]

/-! ### The record model of a stage -/

/-- The syndrome at time `n` read off a stage record agrees with the syndrome of the sector
circuit on the rounds inside the stage. (2406.17653 SI §B) -/
theorem vsynAt_faultFunAt_round (hL : S.IsLive lay) (τ : ℕ) (f : S.Mech → F2) {n : ℕ} {c : β}
    (hnτ : n ≤ τ) (hnc : n ≤ S.death c) (j : κ) :
    S.vsynAt (S.faultFunAt lay τ f) n c j =
      (S.sector lay).vsyn ((S.sector lay).faultFun (S.mask f)) n c j := by
  have hT : n ≤ S.T := hnc.trans (S.death_le c)
  rw [(S.sector lay).vsyn_faultFun (S.mask f) (by simp; omega)]
  simp only [vsynAt, ite_eq_right (show n ≠ S.death c + 1 by omega),
    dite_eq_left (show n < S.T + 1 by omega), faultFunAt, Sum.elim_inl]
  by_cases hb : S.birth c ≤ n
  · rw [ite_eq_left ⟨hnτ, hb, hnc⟩]
    rfl
  · rw [ite_eq_right (show ¬(n ≤ τ ∧ S.birth c ≤ n ∧ n ≤ S.death c) by omega), Matrix.add_apply,
      roErr_mask, ite_eq_right (show ¬(S.birth c ≤ n ∧ n ≤ S.death c) by omega), add_zero,
      SectorCircuit.syn, Matrix.mul_apply]
    simp [xErr_mask_of_lt_birth hL f (b := c) n (by omega)]

/-- At an active detector the syndrome read off the stage record is the syndrome of the sector
circuit. (2406.17653 SI §B) -/
theorem vsynAt_faultFunAt_self (hL : S.IsLive lay) {τ u : ℕ} {b : β} (ha : S.ActiveAt τ u b)
    (f : S.Mech → F2) (j : κ) :
    S.vsynAt (S.faultFunAt lay τ f) u b j =
      (S.sector lay).vsyn ((S.sector lay).faultFun (S.mask f)) u b j := by
  obtain ⟨hb1, hb2, -, -, hτ⟩ := ha
  by_cases hu : u = S.death b + 1
  · have hdτ : S.death b ≤ τ := by omega
    rw [(S.sector lay).vsyn_faultFun (S.mask f) (by simp; have := S.death_le b; omega)]
    simp only [vsynAt, ite_eq_left hu, syn, Matrix.mul_apply, Matrix.of_apply, faultFunAt,
      Sum.elim_inr, ite_eq_left hdτ, Matrix.add_apply, SectorCircuit.syn]
    rw [roErr_mask, ite_eq_right (by omega), add_zero, hu]
  · exact vsynAt_faultFunAt_round hL τ f (by omega) (by omega) j

/-- At an active detector, the previous syndrome carried by the layer is that of the sector
circuit. (2406.17653 SI §B) -/
theorem lay_mul_vsynAt_faultFunAt (hL : S.IsLive lay) {τ u : ℕ} {b : β}
    (ha : S.ActiveAt τ u b) (hu : 1 ≤ u) (f : S.Mech → F2) (j : κ) :
    ((S.sector lay).lay (u - 1) * S.vsynAt (S.faultFunAt lay τ f) (u - 1)) b j =
      ((S.sector lay).lay (u - 1) *
        (S.sector lay).vsyn ((S.sector lay).faultFun (S.mask f)) (u - 1)) b j := by
  obtain ⟨hb1, hb2, -, -, hτ⟩ := ha
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h0 : (S.sector lay).lay (u - 1) b c = 0
  · rw [h0, zero_mul, zero_mul]
  · congr 1
    rcases lay_ne_zero hL h0 with rfl | hc
    · exact vsynAt_faultFunAt_round hL τ f (by omega) (by omega) j
    · exact vsynAt_faultFunAt_round hL τ f (by omega) (by omega) j

/-- **The detectors of stage `τ` flipped by a fault configuration** (2406.17653 SI §B): at an
active detector, those of the sector circuit for the faults that act; the explicit form is
`AFT.SectorCircuit.detFun_faultFun`. -/
theorem detFunAt_faultFunAt (hL : S.IsLive lay) (τ : ℕ) (f : S.Mech → F2) (d : S.Det) :
    S.detFunAt lay τ (S.faultFunAt lay τ f) d =
      if S.ActiveAt τ d.1 d.2.1 then
        (S.sector lay).detFun ((S.sector lay).faultFun (S.mask f)) d
      else 0 := by
  obtain ⟨⟨u, hu⟩, b, j⟩ := d
  by_cases ha : S.ActiveAt τ u b
  · have hact : (S.sector lay).active u b := ⟨fun _ => rfl, fun _ => rfl⟩
    simp only [detFunAt, SectorCircuit.detFun, ite_eq_left ha, ite_eq_left hact, Matrix.add_apply]
    rw [vsynAt_faultFunAt_self hL ha f j]
    congr 1
    split_ifs with h0
    · rfl
    · exact lay_mul_vsynAt_faultFunAt hL ha (by omega) f j
  · simp only [detFunAt, ite_eq_right ha]

/-- The frame faults act: they sit at the preparation of their block. (2406.17653 SI §B) -/
theorem mask_frameEmbed (g : S.Frame → F2) : S.mask (S.frameEmbed g) = S.frameEmbed g := by
  funext μ
  rcases μ with p | p
  · change (if S.LiveMech (.inl p) then S.frameEmbed g (.inl p) else 0) = S.frameEmbed g (.inl p)
    by_cases h1 : S.LiveMech (.inl p)
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      simp only [frameEmbed, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
      rw [dite_eq_right]
      rintro ⟨h2, -⟩
      exact h1 ⟨by omega, by have := S.birth_le_death p.2.1; omega⟩
  · change (if S.LiveMech (.inr p) then S.frameEmbed g (.inr p) else 0) = S.frameEmbed g (.inr p)
    split_ifs <;> rfl

/-- The data errors of a frame configuration: at the preparation of the frame blocks.
(2406.17653 SI, frame operators) -/
theorem dataErr_frameEmbed_eq_zero (g : S.Frame → F2) {n : ℕ} {b : β}
    (h : ¬ (n = S.birth b ∧ S.frameBlk b = true)) :
    (S.sector lay).dataErr (S.frameEmbed g) n b = 0 := by
  funext q
  simp only [SectorCircuit.dataErr, frameEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1
  · simp only [Sum.elim_inl]
    rw [dite_eq_right h]
    rfl
  · rfl

/-- A frame configuration flips no readout. (2406.17653 SI, frame operators) -/
theorem roErr_frameEmbed (g : S.Frame → F2) (n : ℕ) :
    (S.sector lay).roErr (S.frameEmbed g) n = 0 := by
  funext b j
  simp only [SectorCircuit.roErr, frameEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> rfl

variable (S lay)

/-- **The record model of stage `τ`** (Zhou et al., arXiv:2406.17653v2, SI Definition *decoding
strategy*): reference record `0`, the frame and fault flips of the record of stage `τ`, the
detectors of stage `τ` and the outputs measured by stage `τ`. The detectors are not flipped by the
frame variables: the only detectors that see an error at the preparation of a block are the
first-round detectors, which a frame block does not have. -/
def recordModelAt (hL : S.IsLive lay) (τ : ℕ) :
    RecordModel S.Meas S.Frame S.Det (β × Lg) S.Mech where
  ref := 0
  frame := LinearMap.toMatrix' (S.faultLinAt lay τ ∘ₗ S.frameEmbed)
  fault := LinearMap.toMatrix' (S.faultLinAt lay τ)
  det := LinearMap.toMatrix' (S.detLinAt lay τ)
  out := LinearMap.toMatrix' (S.outLinAt τ)
  det_ref := mulVec_zero _
  det_frame g := by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    funext d
    change S.detFunAt lay τ (S.faultFunAt lay τ (S.frameEmbed g)) d = 0
    rw [detFunAt_faultFunAt hL, mask_frameEmbed, (S.sector lay).detFun_faultFun (S.frameEmbed g)]
    obtain ⟨⟨u, hu⟩, b, j⟩ := d
    by_cases ha : S.ActiveAt τ u b
    · have hact : (S.sector lay).active u b := ⟨fun _ => rfl, fun _ => rfl⟩
      simp only [ite_eq_left ha, ite_eq_left hact, roErr_frameEmbed, add_zero, Matrix.mul_zero]
      have hd : (S.sector lay).dataErr (S.frameEmbed g) u b = 0 :=
        dataErr_frameEmbed_eq_zero g fun h => by
          have := ha.2.2.1 h.1
          simp_all
      simp only [Matrix.add_apply, SectorCircuit.syn, Matrix.mul_apply, hd, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, ite_self, Matrix.zero_apply]
      exact add_zero 0
    · simp only [ite_eq_right ha]

end MidSchedule

end AFT
