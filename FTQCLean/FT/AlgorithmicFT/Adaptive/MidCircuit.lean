/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.TransversalSpread
import FTQCLean.FT.AlgorithmicFT.Decoder.StabStages

/-!
# Transversal circuits with mid-circuit transversal measurements and fresh blocks

Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy* and SI Theorem 10 with
feed-forward: a logical circuit measures some blocks transversally at an intermediate time while
the other blocks continue, and prepares fresh blocks later; stage `j` of the decoder decodes the
record available when the `j`-th logical measurement is made. Here such a circuit is modelled in
the frame (sector) picture of `FT/AlgorithmicFT/CNOT/TransversalSpread.lean`, which is also the
virtual sector of the joint-frame circuits of `FT/AlgorithmicFT/Fold/Joint.lean` (blocks
`(b, false)` for the `X` errors of block `b`, `(b, true)` for its `Z` errors).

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

The truncation of the full record at a stage, the dependence of the stage-`τ` model on the
layers up to `τ` only, and the adaptive programs are in `FT/AlgorithmicFT/Adaptive/MidStages.lean`.

**Scope restriction (frame model, noise model):** the record model is the frame (sector) model:
the fault-free reference record is `0` and the frame variables flip the records linearly, as for
`AFT.SectorCircuit.recordModel`; its identification with the Born rule of a stabilizer simulation
of the circuit with mid-circuit measurements is not derived here. The noise model is that of
`FT/AlgorithmicFT/Fold/Joint.lean` (single-qubit faults between layers, readout flips, ideal
syndrome extraction). See `docs/paper-gaps/zhou24_aft_adaptivity.tex` and
`docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Finset Matrix

namespace AFT

/-! ### Coefficients carried backward through the layers -/

section Telescope

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The coefficients `a` carried backward through `k` layers from time `n + k` to time `n`.
(2406.17653 SI Lemma *transversal*, the reliable parity carried to earlier times) -/
def backCoef (A : ℕ → Matrix β β F2) (a : β → F2) : ℕ → ℕ → β → F2
  | 0, _ => a
  | k + 1, n => backCoef A a k (n + 1) ᵥ* A n

/-- **The coefficients `a` at time `K` carried back to time `n ≤ K`**: `a · A (K - 1) ⋯ A n`.
(2406.17653 SI Lemma *transversal*) -/
def coefAt (A : ℕ → Matrix β β F2) (a : β → F2) (K n : ℕ) : β → F2 :=
  backCoef A a (K - n) n

variable (A : ℕ → Matrix β β F2) (a : β → F2) (K : ℕ)

omit [DecidableEq β] in
theorem coefAt_self : coefAt A a K K = a := by
  simp [coefAt, backCoef]

omit [DecidableEq β] in
theorem coefAt_of_lt {n : ℕ} (h : n < K) : coefAt A a K n = coefAt A a K (n + 1) ᵥ* A n := by
  unfold coefAt
  rw [show K - n = (K - (n + 1)) + 1 by omega]
  rfl

omit [DecidableEq β] in
/-- **Telescoping** (2406.17653 SI Lemma *transversal*): for a sequence carried by the layers with
increments `Δ`, `Y (n + 1) = A n Y n + Δ (n + 1)`, the carried coefficients pair `Y n` with the sum
of the increments up to time `n`. -/
theorem vecMul_telescope {γ : Type*} (Y Δ : ℕ → Matrix β γ F2) (h0 : Y 0 = Δ 0)
    (hs : ∀ n, Y (n + 1) = A n * Y n + Δ (n + 1)) :
    ∀ n ≤ K, coefAt A a K n ᵥ* Y n = ∑ m ∈ range (n + 1), coefAt A a K m ᵥ* Δ m := by
  intro n
  induction n with
  | zero => intro _; simp [h0]
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ, ← ih (by omega), coefAt_of_lt A a K (show n < K by omega), hs,
      Matrix.vecMul_add, Matrix.vecMul_vecMul]

/-- Coefficients of a block whose column is the identity in all later layers are not changed.
(2406.17653 SI Lemma *transversal*) -/
theorem coefAt_apply_of_col {b : β} :
    ∀ k n, n + k = K → (∀ m, n ≤ m → m < K → ∀ c, A m c b = (1 : Matrix β β F2) c b) →
      coefAt A a K n b = a b := by
  intro k
  induction k with
  | zero => intro n hn _; rw [show n = K by omega, coefAt_self]
  | succ k ih =>
    intro n hn hcol
    rw [coefAt_of_lt A a K (show n < K by omega), Matrix.vecMul, dotProduct]
    simp_rw [hcol n le_rfl (by omega), Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ b, ite_eq_left (Finset.mem_univ b)]
    exact ih (n + 1) (by omega) fun m hm hmK c => hcol m (by omega) hmK c

/-- Coefficients supported on blocks whose rows are the identity in all later layers are not
changed. (2406.17653 SI Lemma *transversal*) -/
theorem coefAt_eq_of_rows :
    ∀ k n, n + k = K → (∀ m, n ≤ m → m < K → ∀ c, a c ≠ 0 → ∀ b, A m c b =
      (1 : Matrix β β F2) c b) → coefAt A a K n = a := by
  intro k
  induction k with
  | zero => intro n hn _; rw [show n = K by omega, coefAt_self]
  | succ k ih =>
    intro n hn hrow
    rw [coefAt_of_lt A a K (show n < K by omega),
      ih (n + 1) (by omega) fun m hm hmK c => hrow m (by omega) hmK c]
    funext b
    rw [Matrix.vecMul, dotProduct]
    have : ∀ c, a c * A n c b = a c * (1 : Matrix β β F2) c b := by
      intro c
      by_cases hc : a c = 0
      · rw [hc, zero_mul, zero_mul]
      · rw [hrow n le_rfl (by omega) c hc b]
    simp_rw [this, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ b, ite_eq_left (Finset.mem_univ b)]

end Telescope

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

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
@[simp] theorem sector_T : (S.sector lay).T = S.T := rfl

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
@[simp] theorem sector_check : (S.sector lay).check = S.check := rfl

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
@[simp] theorem sector_logical : (S.sector lay).logical = S.logical := rfl

omit [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg]
  [DecidableEq Lg] in
theorem sector_syn (x : Matrix β ι F2) : (S.sector lay).syn x = S.syn x := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem xErr_add' (f f' : S.Mech → F2) (n : ℕ) :
    (S.sector lay).xErr (f + f') n = (S.sector lay).xErr f n + (S.sector lay).xErr f' n :=
  (S.sector lay).xErr_add f f' n

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
theorem roErr_add' (f f' : S.Mech → F2) (n : ℕ) :
    (S.sector lay).roErr (f + f') n = (S.sector lay).roErr f n + (S.sector lay).roErr f' n :=
  (S.sector lay).roErr_add f f' n

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem xErr_smul' (a : F2) (f : S.Mech → F2) (n : ℕ) :
    (S.sector lay).xErr (a • f) n = a • (S.sector lay).xErr f n :=
  (S.sector lay).xErr_smul a f n

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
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

omit [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg]
  [DecidableEq Lg] in
theorem vsynAt_add (z z' : S.Meas → F2) (u : ℕ) :
    S.vsynAt (z + z') u = S.vsynAt z u + S.vsynAt z' u := by
  funext b j
  simp only [vsynAt, Matrix.add_apply, Pi.add_apply, syn, Matrix.mul_apply, Matrix.of_apply,
    add_mul, Finset.sum_add_distrib]
  split_ifs <;> simp

omit [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg]
  [DecidableEq Lg] in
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

omit [Fintype β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg]
  [DecidableEq Lg] in
/-- A layer is the identity on the row of a block not alive across it. (2406.17653 SI §B) -/
theorem lay_apply_of_not_step_left (hL : S.IsLive lay) {n : ℕ} {b : β}
    (hb : ¬ (S.birth b ≤ n ∧ n < S.death b)) (c : β) :
    (S.sector lay).lay n b c = (1 : Matrix β β F2) b c := by
  unfold SectorCircuit.lay
  split_ifs with h
  · by_contra hne
    exact hb (hL ⟨n, h⟩ b c hne).1
  · rfl

omit [Fintype β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg]
  [DecidableEq Lg] in
/-- A layer is the identity on the column of a block not alive across it. (2406.17653 SI §B) -/
theorem lay_apply_of_not_step_right (hL : S.IsLive lay) {n : ℕ} {c : β}
    (hc : ¬ (S.birth c ≤ n ∧ n < S.death c)) (b : β) :
    (S.sector lay).lay n b c = (1 : Matrix β β F2) b c := by
  unfold SectorCircuit.lay
  split_ifs with h
  · by_contra hne
    exact hc (hL ⟨n, h⟩ b c hne).2
  · rfl

omit [Fintype β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg]
  [DecidableEq Lg] in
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

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- On the row of a block not alive across it, a layer acts as the identity. (2406.17653 SI §B) -/
theorem lay_mul_apply_of_not_step {γ : Type*} (hL : S.IsLive lay) {n : ℕ} {b : β}
    (hb : ¬ (S.birth b ≤ n ∧ n < S.death b)) (M : Matrix β γ F2) (j : γ) :
    ((S.sector lay).lay n * M) b j = M b j := by
  rw [Matrix.mul_apply]
  simp_rw [lay_apply_of_not_step_left hL hb, Matrix.one_apply]
  simp

variable (S lay)

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
/-- The data errors that act. (2406.17653 SI §B) -/
theorem dataErr_mask (f : S.Mech → F2) (n : ℕ) (b : β) (q : ι) :
    (S.sector lay).dataErr (S.mask f) n b q =
      if S.birth b ≤ n ∧ n ≤ S.death b + 1 then (S.sector lay).dataErr f n b q else 0 := by
  simp only [SectorCircuit.dataErr, mask, LinearMap.coe_mk, AddHom.coe_mk, LiveMech]
  split_ifs <;> simp_all

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
/-- The readout flips that act. (2406.17653 SI §B) -/
theorem roErr_mask (f : S.Mech → F2) (n : ℕ) (b : β) (j : κ) :
    (S.sector lay).roErr (S.mask f) n b j =
      if S.birth b ≤ n ∧ n ≤ S.death b then (S.sector lay).roErr f n b j else 0 := by
  simp only [SectorCircuit.roErr, mask, LinearMap.coe_mk, AddHom.coe_mk, LiveMech]
  split_ifs <;> simp_all

variable {S lay}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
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

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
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

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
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

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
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

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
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

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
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

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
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

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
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

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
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

/-! ### Increments of the syndromes -/

/-- The syndrome discrepancy at time `n`: the syndrome of the accumulated errors plus the readout
flips. (2406.17653 SI Lemma *transversal*) -/
def synErr (f : S.Mech → F2) (n : ℕ) : Matrix β κ F2 :=
  S.syn ((S.sector lay).xErr (S.mask f) n) + (S.sector lay).roErr (S.mask f) n

/-- **The detector increment** at time `n`: the syndromes of the data faults of slot `n`, the
readout flips of round `n` and those of round `n - 1` carried by the layer; at an active detector
it is the value of the detector (`AFT.MidSchedule.detFunAt_eq_defect`). (2406.17653 SI §B) -/
def defect (f : S.Mech → F2) (n : ℕ) : Matrix β κ F2 :=
  S.syn ((S.sector lay).dataErr (S.mask f) n) + (S.sector lay).roErr (S.mask f) n +
    if n = 0 then 0 else (S.sector lay).lay (n - 1) * (S.sector lay).roErr (S.mask f) (n - 1)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem synErr_zero (f : S.Mech → F2) : S.synErr lay f 0 = S.defect lay f 0 := by
  simp [synErr, defect, SectorCircuit.xErr]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem synErr_succ (f : S.Mech → F2) (n : ℕ) :
    S.synErr lay f (n + 1) = (S.sector lay).lay n * S.synErr lay f n + S.defect lay f (n + 1) := by
  have key : ∀ A B C D : Matrix β κ F2, A + B + C = A + D + (B + C + D) := fun A B C D => by
    calc A + B + C = A + B + C + (D + D) := by rw [ZModModule.add_self, add_zero]
      _ = _ := by abel
  simp only [synErr, defect, SectorCircuit.xErr, Nat.add_sub_cancel, Nat.add_one_ne_zero,
    ite_false, syn, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_add]
  exact key _ _ _ _

variable {S lay}

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- **At an active detector of stage `τ`, the detector of a fault configuration is its
increment.** (2406.17653 SI §B) -/
theorem detFunAt_eq_defect (hL : S.IsLive lay) {τ u : ℕ} (hu : u < S.T + 2) {b : β}
    (ha : S.ActiveAt τ u b) (f : S.Mech → F2) (j : κ) :
    S.detFunAt lay τ (S.faultFunAt lay τ f) (⟨u, hu⟩, b, j) = S.defect lay f u b j := by
  have hact : (S.sector lay).active u b := ⟨fun _ => rfl, fun _ => rfl⟩
  rw [detFunAt_faultFunAt hL, (S.sector lay).detFun_faultFun (S.mask f)]
  simp only [ite_eq_left ha, ite_eq_left hact]
  rfl

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- The increment vanishes before the preparation of a block. (2406.17653 SI §B) -/
theorem defect_eq_zero_of_lt_birth (hL : S.IsLive lay) (f : S.Mech → F2) {u : ℕ} {b : β}
    (h : u < S.birth b) (j : κ) : S.defect lay f u b j = 0 := by
  have h1 : S.syn ((S.sector lay).dataErr (S.mask f) u) b j = 0 := by
    simp only [syn, Matrix.mul_apply, transpose_apply, dataErr_mask,
      ite_eq_right (show ¬(S.birth b ≤ u ∧ u ≤ S.death b + 1) by omega), zero_mul,
      Finset.sum_const_zero]
  have h2 : (S.sector lay).roErr (S.mask f) u b j = 0 := by
    rw [roErr_mask, ite_eq_right (by omega)]
  have h3 : (if u = 0 then 0 else
      (S.sector lay).lay (u - 1) * (S.sector lay).roErr (S.mask f) (u - 1)) b j = 0 := by
    split_ifs
    · rfl
    · rw [lay_mul_apply_of_not_step hL (by omega), roErr_mask, ite_eq_right (by omega)]
  simp only [defect, Matrix.add_apply, h1, h2, h3, add_zero]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- The increment vanishes after the transversal measurement of a block. (2406.17653 SI §B) -/
theorem defect_eq_zero_of_gt_death (hL : S.IsLive lay) (f : S.Mech → F2) {u : ℕ} {b : β}
    (h : S.death b + 1 < u) (j : κ) : S.defect lay f u b j = 0 := by
  have h1 : S.syn ((S.sector lay).dataErr (S.mask f) u) b j = 0 := by
    simp only [syn, Matrix.mul_apply, transpose_apply, dataErr_mask,
      ite_eq_right (show ¬(S.birth b ≤ u ∧ u ≤ S.death b + 1) by omega), zero_mul,
      Finset.sum_const_zero]
  have h2 : (S.sector lay).roErr (S.mask f) u b j = 0 := by
    rw [roErr_mask, ite_eq_right (by omega)]
  have h3 : (if u = 0 then 0 else
      (S.sector lay).lay (u - 1) * (S.sector lay).roErr (S.mask f) (u - 1)) b j = 0 := by
    split_ifs
    · rfl
    · rw [lay_mul_apply_of_not_step hL (by omega), roErr_mask, ite_eq_right (by omega)]
  simp only [defect, Matrix.add_apply, h1, h2, h3, add_zero]

/-! ### The transversal distance property at every stage -/

/-- The output coefficients of a parity `c₀` on the outputs of stage `τ`. (2406.17653 SI Lemma
*transversal*) -/
def outCoef (S : MidSchedule β ι κ Lg) (τ : ℕ) (c₀ : β × Lg → F2) (ℓ : Lg) (b : β) : F2 :=
  if S.measBlk b = true ∧ S.death b ≤ τ then c₀ (b, ℓ) else 0

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq Lg] in
/-- **A parity of the outputs of stage `τ`, evaluated on a fault configuration**, is the sum over
the logical representatives of their pairing with the final errors summed with the output
coefficients. (2406.17653 SI Lemma *transversal*) -/
theorem dotProduct_outLinAt (hL : S.IsLive lay) (τ : ℕ) (c₀ : β × Lg → F2) (f : S.Mech → F2) :
    c₀ ⬝ᵥ S.outLinAt τ (S.faultFunAt lay τ f) = ∑ ℓ, S.logical ℓ ⬝ᵥ
      (S.outCoef τ c₀ ℓ ᵥ* (S.sector lay).xErr (S.mask f) (S.T + 1)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Matrix.vecMul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfz : ∀ q, (S.sector lay).xErr (S.mask f) (S.T + 1) b q =
      (S.sector lay).xErr (S.mask f) (S.death b + 1) b q := by
    intro q
    have h := xErr_mask_frozen hL f b (S.T - S.death b)
    rw [show S.death b + 1 + (S.T - S.death b) = S.T + 1 by have := S.death_le b; omega] at h
    rw [h]
  simp only [outLinAt, outCoef, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hb
  · simp only [faultFunAt, Sum.elim_inr, ite_eq_left hb.2, Finset.mul_sum, hfz]
    exact Finset.sum_congr rfl fun q _ => by ring
  · simp

omit [Fintype β] [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- The data errors of one frame variable: one error at the preparation of its block.
(2406.17653 SI, frame operators) -/
theorem dataErr_frameEmbed_single (cf : {b : β // S.frameBlk b = true}) (q : ι) (m : ℕ) (b : β)
    (q' : ι) : (S.sector lay).dataErr (S.frameEmbed (Pi.single (cf, q) 1)) m b q' =
      if m = S.birth b ∧ b = cf.val ∧ q' = q then 1 else 0 := by
  by_cases h3 : m = S.birth b ∧ b = cf.val ∧ q' = q
  · obtain ⟨rfl, rfl, rfl⟩ := h3
    have h1 : S.birth cf.val < S.T + 2 := by
      have := (S.birth_le_death cf.val).trans (S.death_le cf.val); omega
    simp [SectorCircuit.dataErr, frameEmbed, h1, cf.property]
  · rw [ite_eq_right h3]
    simp only [SectorCircuit.dataErr, frameEmbed, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1
    · simp only [Sum.elim_inl]
      split_ifs with h4
      · rw [Pi.single_apply, ite_eq_right]
        intro h5
        exact h3 ⟨h4.1, congrArg Subtype.val (Prod.mk.inj h5).1, (Prod.mk.inj h5).2⟩
      · rfl
    · rfl

omit [DecidableEq Lg] in
/-- **The output coefficients carried to the preparation of a frame block vanish** for a reliable
output parity (Zhou et al., arXiv:2406.17653v2, SI Lemma *trivial_action*, Case 2): a reliable
parity sees no frame variable, and the frame variable `(b, q)` reaches the outputs through the
coefficients carried back to the preparation of `b`. -/
theorem coefAt_birth_eq_zero (hL : S.IsLive lay) (τ : ℕ)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ)
    (c : (S.recordModelAt lay hL τ).ReliableParity) (cf : {b : β // S.frameBlk b = true})
    (ℓ : Lg) :
    coefAt (S.sector lay).lay (S.outCoef τ c.val ℓ) (S.T + 1) (S.birth cf.val) cf.val = 0 := by
  set α : Lg → F2 := fun ℓ =>
    coefAt (S.sector lay).lay (S.outCoef τ c.val ℓ) (S.T + 1) (S.birth cf.val) cf.val
  have hzero : ∑ ℓ, α ℓ • S.logical ℓ = 0 := by
    funext q
    set e := S.frameEmbed (Pi.single (cf, q) 1)
    have h0 : c.val ⬝ᵥ ((S.recordModelAt lay hL τ).frameLogical *ᵥ Pi.single (cf, q) 1) = 0 := by
      rw [dotProduct_mulVec, c.property, zero_dotProduct]
    have h1 : c.val ⬝ᵥ S.outLinAt τ (S.faultFunAt lay τ e) = 0 := by
      rw [← h0]
      congr 1
      change _ = (LinearMap.toMatrix' (S.outLinAt τ) *
        LinearMap.toMatrix' (S.faultLinAt lay τ ∘ₗ S.frameEmbed)) *ᵥ _
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      rfl
    rw [dotProduct_outLinAt hL, mask_frameEmbed] at h1
    change ∑ ℓ, S.logical ℓ ⬝ᵥ (S.outCoef τ c.val ℓ ᵥ* (S.sector lay).xErr e (S.T + 1)) = 0 at h1
    have hv : ∀ ℓ, S.outCoef τ c.val ℓ ᵥ* (S.sector lay).xErr e (S.T + 1) =
        fun q' => if q' = q then α ℓ else 0 := by
      intro ℓ
      have ht := vecMul_telescope (S.sector lay).lay (S.outCoef τ c.val ℓ) (S.T + 1)
        ((S.sector lay).xErr e) ((S.sector lay).dataErr e) rfl (fun n => rfl) (S.T + 1) le_rfl
      rw [coefAt_self] at ht
      rw [ht]
      funext q'
      rw [Finset.sum_apply, Finset.sum_eq_single (S.birth cf.val)]
      · simp only [Matrix.vecMul, dotProduct, e, dataErr_frameEmbed_single]
        rw [Finset.sum_eq_single cf.val]
        · by_cases hq : q' = q
          · simp [hq, α]
          · simp [hq]
        · intro b _ hb
          simp [hb]
        · simp
      · intro m _ hm
        simp only [Matrix.vecMul, dotProduct, e, dataErr_frameEmbed_single]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : b = cf.val
        · subst hb; simp [hm]
        · simp [hb]
      · intro hm
        exfalso
        apply hm
        have := (S.birth_le_death cf.val).trans (S.death_le cf.val)
        exact Finset.mem_range.2 (by omega)
    simp only [hv, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  exact (Fintype.linearIndependent_iff.1 hind) _ hzero ℓ

/-- **The transversal distance property at stage `τ`, qubit form** (Zhou et al.,
arXiv:2406.17653v2, SI Lemma *transversal* with `t = 1` and Lemma *trivial_action*, for a circuit
with mid-circuit measurements and fresh blocks): if the code has distance `d` for the measured
logical representatives and these are linearly independent, the data faults of every logical
fault configuration of the decoding problem of stage `τ` sit on at least `d` distinct qubit
positions of a block.

The proof sums the final errors of the blocks measured by stage `τ` with the coefficients of a
reliable parity and carries the coefficients back through the layers
(`AFT.vecMul_telescope`): the syndrome of the sum is the sum of the detector increments paired
with the carried coefficients. Each pairing vanishes: at an active detector the increment
vanishes; outside a lifetime it vanishes; at the preparation of a frame block the carried
coefficient vanishes (`AFT.MidSchedule.coefAt_birth_eq_zero`); at the measurement of an
unmeasured block and after stage `τ` the carried coefficient is the output coefficient, which
vanishes there. -/
theorem dist_le_card_of_dataQubits_at (hL : S.IsLive lay) (τ : ℕ) {d : ℕ}
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ) (f : S.Mech → F2)
    (hf : (S.recordModelAt lay hL τ).problem.IsLogical f) (Q : Finset ι)
    (hQ : ∀ (u : Fin (S.T + 2)) (b : β) (q : ι), f (.inl (u, b, q)) ≠ 0 → q ∈ Q) : d ≤ #Q := by
  obtain ⟨hH, hLf⟩ := hf
  obtain ⟨c, hc⟩ : ∃ c : (S.recordModelAt lay hL τ).ReliableParity,
      ((S.recordModelAt lay hL τ).problem.L *ᵥ f) c ≠ 0 := by
    by_contra h
    push Not at h
    exact hLf (funext h)
  rw [RecordModel.problem_L_mulVec] at hc
  change c.val ⬝ᵥ (LinearMap.toMatrix' (S.outLinAt τ) *ᵥ
    (LinearMap.toMatrix' (S.faultLinAt lay τ) *ᵥ f)) ≠ 0 at hc
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at hc
  change c.val ⬝ᵥ S.outLinAt τ (S.faultFunAt lay τ f) ≠ 0 at hc
  rw [dotProduct_outLinAt hL] at hc
  -- the detectors of stage `τ` vanish
  have hdet : ∀ (u : ℕ) (hu : u < S.T + 2) (b : β) (j : κ), S.ActiveAt τ u b →
      S.defect lay f u b j = 0 := by
    intro u hu b j ha
    have h := congrFun hH (⟨u, hu⟩, b, j)
    rw [RecordModel.problem_H_mulVec] at h
    change (LinearMap.toMatrix' (S.detLinAt lay τ) *ᵥ
      (LinearMap.toMatrix' (S.faultLinAt lay τ) *ᵥ f)) _ = 0 at h
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
    rw [← detFunAt_eq_defect hL hu ha]
    exact h
  set X := (S.sector lay).xErr (S.mask f) (S.T + 1)
  set v : Lg → ι → F2 := fun ℓ => S.outCoef τ c.val ℓ ᵥ* X
  -- the summed final errors are undetected by the code
  have hsyn : ∀ ℓ, S.check *ᵥ v ℓ = 0 := by
    intro ℓ
    set a := S.outCoef τ c.val ℓ
    have hcv : S.check *ᵥ v ℓ = a ᵥ* S.synErr lay f (S.T + 1) := by
      have hro : (S.sector lay).roErr (S.mask f) (S.T + 1) = 0 := by
        funext b j; simp [SectorCircuit.roErr]
      funext j
      simp only [v, synErr, hro, add_zero, mulVec, vecMul, dotProduct, syn, Matrix.mul_apply,
        transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => by ring
    have ht := vecMul_telescope (S.sector lay).lay a (S.T + 1) (S.synErr lay f) (S.defect lay f)
      (S.synErr_zero lay f) (S.synErr_succ lay f) (S.T + 1) le_rfl
    rw [coefAt_self] at ht
    rw [hcv, ht]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmT : m < S.T + 2 := Finset.mem_range.1 hm
    funext j
    simp only [vecMul, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : m < S.birth b
    · rw [defect_eq_zero_of_lt_birth hL f h1, mul_zero]
    by_cases h2 : S.death b + 1 < m
    · rw [defect_eq_zero_of_gt_death hL f h2, mul_zero]
    by_cases ha : S.ActiveAt τ m b
    · rw [hdet m hmT b j ha, mul_zero]
    suffices hα : coefAt (S.sector lay).lay a (S.T + 1) m b = 0 by rw [hα, zero_mul]
    by_cases hτ : τ + 1 ≤ m
    · have hrow : coefAt (S.sector lay).lay a (S.T + 1) m = a := by
        refine coefAt_eq_of_rows _ a (S.T + 1) (S.T + 1 - m) m (by omega) ?_
        intro m' hm' _ c' hc' b'
        have hdc : S.death c' ≤ τ := by
          by_contra hne
          exact hc' (by simp [a, outCoef, hne])
        exact lay_apply_of_not_step_left hL (by omega) b'
      rw [hrow]
      simp only [a, outCoef]
      rw [ite_eq_right]
      rintro ⟨hm1, hm2⟩
      have := S.birth_le_death b
      exact ha ⟨by omega, by omega, fun h => by omega, fun _ => hm1, Or.inr ⟨by omega, by omega⟩⟩
    · by_cases hfb : m = S.birth b ∧ S.frameBlk b = true
      · obtain ⟨rfl, hfr⟩ := hfb
        exact coefAt_birth_eq_zero hL τ hind c ⟨b, hfr⟩ ℓ
      · by_cases hmb : m = S.death b + 1 ∧ S.measBlk b = false
        · have hcol : coefAt (S.sector lay).lay a (S.T + 1) m b = a b := by
            refine coefAt_apply_of_col _ a (S.T + 1) (S.T + 1 - m) m (by omega) ?_
            intro m' hm' _ c'
            exact lay_apply_of_not_step_right hL (by omega) c'
          rw [hcol]
          simp [a, outCoef, hmb.2]
        · exfalso
          refine ha ⟨by omega, by omega, fun h => ?_, fun h => ?_, Or.inl (by omega)⟩
          · simpa [h] using hfb
          · simpa [h] using hmb
  -- some logical sees the summed errors
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, S.logical ℓ ⬝ᵥ v ℓ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (Finset.sum_eq_zero fun ℓ _ => h ℓ)
  refine (hdist (v ℓ) (hsyn ℓ) ℓ hℓ).trans ?_
  rw [← F2.card_support]
  refine Finset.card_le_card fun q hq => ?_
  have hvq : v ℓ q ≠ 0 := F2.mem_support.1 hq
  by_contra hno
  apply hvq
  have hzero : ∀ (u : Fin (S.T + 2)) (b : β), S.mask f (.inl (u, b, q)) = 0 := fun u b => by
    have : f (.inl (u, b, q)) = 0 := by
      by_contra hfu
      exact hno (hQ u b q hfu)
    simp [mask, this]
  simp only [v, vecMul, dotProduct, X, (S.sector lay).xErr_apply_eq_zero (S.mask f) q hzero,
    mul_zero, Finset.sum_const_zero]

/-- **The transversal distance property at every stage** (Zhou et al., arXiv:2406.17653v2, SI
Lemma *transversal* with `t = 1` and Lemma *trivial_action*): every logical fault configuration of
the decoding problem of stage `τ` has weight at least `d`. -/
theorem dist_spread_at (hL : S.IsLive lay) (τ : ℕ) {d : ℕ}
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ) (f : S.Mech → F2)
    (hf : (S.recordModelAt lay hL τ).problem.IsLogical f) : d ≤ 1 * hammingNorm f := by
  rw [one_mul]
  refine (dist_le_card_of_dataQubits_at hL τ hdist hind f hf ((F2.support f).biUnion
    (Sum.elim (fun p => {p.2.2}) fun _ => ∅)) fun u b q hf => ?_).trans ?_
  · exact Finset.mem_biUnion.2 ⟨.inl (u, b, q), F2.mem_support.2 hf, by simp⟩
  · rw [← F2.card_support]
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ μ ∈ F2.support f, #((Sum.elim (fun p => {p.2.2}) fun _ => ∅ : S.Mech → Finset ι) μ)
        ≤ ∑ _μ ∈ F2.support f, 1 := Finset.sum_le_sum fun μ _ => by
          rcases μ with p | p <;> simp
      _ = #(F2.support f) := by simp

/-! ### The degree of the decoding problem of every stage -/

/-- **The checks of stage `τ` are among those of the whole circuit**: a nonzero entry of the
check matrix of stage `τ` is a nonzero entry of the check matrix of the circuit run to the end
with every detector active. (2406.17653 SI §B) -/
theorem H_ne_zero_of_H_at_ne_zero (hL : S.IsLive lay) (τ : ℕ) {d : S.Det} {μ : S.Mech}
    (h : (S.recordModelAt lay hL τ).problem.H d μ ≠ 0) :
    (S.sector lay).recordModel.problem.H d μ ≠ 0 := by
  have e1 : (S.recordModelAt lay hL τ).problem.H d μ =
      S.detFunAt lay τ (S.faultFunAt lay τ (Pi.single μ 1)) d := by
    have e0 : (S.recordModelAt lay hL τ).problem.H d μ =
        ((S.recordModelAt lay hL τ).problem.H *ᵥ Pi.single μ 1) d := by
      rw [mulVec_single_one]; rfl
    rw [e0, RecordModel.problem_H_mulVec]
    change (LinearMap.toMatrix' (S.detLinAt lay τ) *ᵥ
      (LinearMap.toMatrix' (S.faultLinAt lay τ) *ᵥ _)) d = _
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    rfl
  have e2 : (S.sector lay).recordModel.problem.H d μ =
      (S.sector lay).detFun ((S.sector lay).faultFun (Pi.single μ 1)) d := by
    have e0 : (S.sector lay).recordModel.problem.H d μ =
        ((S.sector lay).recordModel.problem.H *ᵥ Pi.single μ 1) d := by
      rw [mulVec_single_one]; rfl
    rw [e0, (S.sector lay).problem_H_mulVec_apply, (S.sector lay).detFun_faultFun]
  rw [e1, detFunAt_faultFunAt hL] at h
  rw [e2]
  split_ifs at h with ha
  · by_cases hμ : S.LiveMech μ
    · have hm : S.mask (Pi.single μ 1) = Pi.single μ 1 := by
        funext μ'
        change (if S.LiveMech μ' then _ else 0) = _
        split_ifs with h'
        · rfl
        · rw [Pi.single_apply, ite_eq_right]
          rintro rfl
          exact h' hμ
      rwa [hm] at h
    · have hm : S.mask (Pi.single μ 1) = 0 := by
        funext μ'
        change (if S.LiveMech μ' then _ else 0) = _
        split_ifs with h'
        · rw [Pi.single_apply, ite_eq_right]
          · rfl
          rintro rfl
          exact hμ h'
        · rfl
      exfalso
      apply h
      rw [hm]
      change (S.sector lay).detLin ((S.sector lay).faultLin 0) d = 0
      rw [map_zero, map_zero, Pi.zero_apply]
  · exact absurd rfl h

variable {a : ℕ}

/-- The adjacency of the decoding graph of stage `τ` is decidable. -/
instance (hL : S.IsLive lay) (τ : ℕ) :
    DecidableRel (S.recordModelAt lay hL τ).problem.adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

/-- The rows of the check matrix of stage `τ` have weight at most `r + 1 + a`. (2406.17653 SI
Lemma *decoding_graph_degree*) -/
theorem hammingNorm_row_le_at (hL : S.IsLive lay) (τ : ℕ) {r : ℕ} (ha : 1 ≤ a)
    (hrow : S.check.RowWeightLe r) (hlr : ∀ n, (lay n).RowWeightLe a) (d : S.Det) :
    hammingNorm ((S.recordModelAt lay hL τ).problem.H.row d) ≤ r + 1 + a := by
  refine le_trans ?_ ((S.sector lay).hammingNorm_row_le ha hrow hlr d)
  exact Finset.card_le_card fun μ' hμ' => Finset.mem_filter.2 ⟨Finset.mem_univ _,
    H_ne_zero_of_H_at_ne_zero hL τ (Finset.mem_filter.1 hμ').2⟩

/-- The columns of the check matrix of stage `τ` have weight at most `max c (a + 1)`.
(2406.17653 SI Lemma *decoding_graph_degree*) -/
theorem hammingNorm_col_le_at (hL : S.IsLive lay) (τ : ℕ) {c : ℕ} (ha : 1 ≤ a)
    (hcol : S.check.ColWeightLe c) (hlc : ∀ n, (lay n).ColWeightLe a) (μ : S.Mech) :
    hammingNorm ((S.recordModelAt lay hL τ).problem.H.col μ) ≤ max c (a + 1) := by
  refine le_trans ?_ ((S.sector lay).hammingNorm_col_le ha hcol hlc μ)
  exact Finset.card_le_card fun d hd => Finset.mem_filter.2 ⟨Finset.mem_univ _,
    H_ne_zero_of_H_at_ne_zero hL τ (Finset.mem_filter.1 hd).2⟩

/-- **The degree bound at every stage** (Zhou et al., arXiv:2406.17653v2, SI Lemma
*decoding_graph_degree*): the decoding graph of stage `τ` has degree at most
`(r + a) · max c (a + 1)` when the checks have row weight `r` and column weight `c` and the
layers have row and column weight `a`. -/
theorem degree_le_at (hL : S.IsLive lay) (τ : ℕ) {r c : ℕ} (ha : 1 ≤ a)
    (hrow : S.check.RowWeightLe r) (hcol : S.check.ColWeightLe c)
    (hlr : ∀ n, (lay n).RowWeightLe a) (hlc : ∀ n, (lay n).ColWeightLe a) (μ : S.Mech) :
    ((S.recordModelAt lay hL τ).problem.adjGraph.neighborFinset μ).card ≤
      (r + a) * max c (a + 1) := by
  have := (S.recordModelAt lay hL τ).problem.degree_adjGraph_le
    (hammingNorm_row_le_at hL τ ha hrow hlr) (hammingNorm_col_le_at hL τ ha hcol hlc) μ
  simpa [show r + 1 + a - 1 = r + a by omega] using this

end MidSchedule

end AFT
