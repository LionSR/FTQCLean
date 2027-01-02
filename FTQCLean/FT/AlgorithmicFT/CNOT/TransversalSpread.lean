/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.Circuit

/-!
# The transversal distance property for transversal CNOT circuits on CSS codes

Zhou et al., arXiv:2406.17653v2, SI Lemma *transversal* and Lemma *trivial_action*, show that in
a transversal circuit every logical fault configuration has weight at least `d/t`, with `t` the
spread of a fault within one code block. In `AFT.AFTModel` this enters as the assumed field
`dist_spread`. Here it is proved, with `t = 1`, for one Pauli sector of a non-adaptive circuit of
transversal CNOT layers on `B` blocks of a CSS code.

## The model (one sector)

We describe the `X` sector; the `Z` sector is the same with the roles of the two check matrices
and of the two initialization bases exchanged and each layer transposed.

* Blocks `β`, qubits `ι` of a block, checks `κ` of the code that detect the errors of the sector
  (`check`, the `Z` checks for `X` errors) and logical representatives `logical` (the `Z̄`
  operators read by a transversal `Z` measurement).
* Every block is initialized at time `0`, then undergoes `T + 1` rounds of ideal syndrome
  extraction `0, …, T`; between rounds `n` and `n + 1` a transversal layer acts on the error
  vectors of the sector by the block matrix `layer n` (for a transversal CNOT from block `c` to
  block `t`, `x_t ↦ x_t + x_c`). After round `T` the blocks with `measBlk` are measured
  transversally in the basis of the sector.
* Blocks with `frameBlk` are initialized in the other basis (`|+⟩` for the `X` sector); the
  errors of the sector on them at time `0` are the frame variables (Zhou et al., SI, the frame
  operators). On the other blocks the first round is deterministic.
* Faults: an error of the sector on qubit `q` of block `b` in slot `u ∈ {0, …, T + 1}` (before
  round `u`; slot `T + 1` is before the final measurement), and a flip of the outcome of check `j`
  of block `b` in round `s ∈ {0, …, T}` (data–syndrome noise).
* Detectors: round `0` on the blocks without `frameBlk`; the comparison of round `n + 1` with the
  layer applied to round `n`; and the comparison of the final checks recomputed from the measured
  data with round `T`, on the blocks with `measBlk`. Outputs: `logical ℓ · y_b` on the blocks with
  `measBlk`.

## Main results

* `AFT.SectorCircuit.recordModel`: the affine record model of the sector.
* `AFT.SectorCircuit.problem_H_mulVec_apply`: the detectors flipped by a fault configuration; every
  fault flips detectors at one or two adjacent times only.
* `AFT.SectorCircuit.dist_spread`: **the transversal distance property** `d ≤ 1 · |f|` for every
  logical fault configuration `f`, for any layers and any distance-`d` code (with linearly
  independent logical representatives). Faults touching the frame blocks at time `0` (Case 2 of
  SI Lemma *trivial_action*) are covered: the reliable outputs see no frame operator.
* `AFT.SectorCircuit.degree_le`: the adjacency degree is at most `(r + a) · max c (a + 1)` for
  checks of row weight `≤ r` and column weight `≤ c` and layers of row and column weight `≤ a`.
* `AFT.SectorCircuit.aftModel`, `AFT.SectorCircuit.tvDist_le_zhou`: the `AFTModel` with
  `dist_spread` proved, and the total-variation theorem for the sector.
* `AFT.surfaceSector`, `AFT.surfaceSector_tvDist_le`: the instance on `surfaceCode m`.

**Scope restriction (transversal CNOT circuits, one sector):** the layers are arbitrary block
matrices (transversal CNOT layers among them); transversal `H` and `S`, which mix the sectors, are
not included. Syndrome extraction is ideal and the noise is phenomenological. Each Pauli sector is a
separate decoding problem (a `Y` error is one fault in each sector). See
`docs/paper-gaps/zhou24_aft_boundary_cluster.tex`.
-/

open Finset Matrix
open ComposableFT (tvDist)

namespace AFT

/-- In a module over `F₂`, a repeated summand cancels. -/
theorem add_add_add_cancel_of_F2 {V : Type*} [AddCommGroup V] [Module F2 V] (a b c e : V) :
    a + b + c + (a + e) = b + c + e := by
  have h := ZModModule.add_self a
  calc a + b + c + (a + e) = (a + a) + (b + c + e) := by abel
    _ = b + c + e := by rw [h, zero_add]

/-- One Pauli sector of a non-adaptive circuit of transversal layers on blocks `β` of a CSS code
(module docstring). -/
structure SectorCircuit (β ι κ Lg : Type*) where
  /-- The number of layers; there are `T + 1` syndrome-extraction rounds. -/
  T : ℕ
  /-- The action of layer `n` (between rounds `n` and `n + 1`) on the error vectors of the
  sector. -/
  layer : Fin T → Matrix β β F2
  /-- The checks detecting the errors of the sector. -/
  check : Matrix κ ι F2
  /-- The logical representatives read by the final transversal measurement. -/
  logical : Matrix Lg ι F2
  /-- The blocks initialized in the other basis, whose initial errors are frame variables. -/
  frameBlk : β → Bool
  /-- The blocks measured at the end in the basis of the sector. -/
  measBlk : β → Bool

namespace SectorCircuit

variable {β ι κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] (S : SectorCircuit β ι κ Lg)

/-- Fault mechanisms: data errors in slots `0, …, T + 1` and readout flips in rounds
`0, …, T`. -/
abbrev Mech := (Fin (S.T + 2) × β × ι) ⊕ (Fin (S.T + 1) × β × κ)

/-- Records: the check outcomes of the rounds and the final transversal measurement. -/
abbrev Meas := (Fin (S.T + 1) × β × κ) ⊕ (β × ι)

/-- Detectors: one per time `0, …, T + 1`, block and check. -/
abbrev Det := Fin (S.T + 2) × β × κ

/-- Frame variables: an error of the sector on a qubit of a frame block at time `0`. -/
abbrev Frame := {b : β // S.frameBlk b = true} × ι

/-- The layer between times `n` and `n + 1`, the identity from time `T` on. -/
def lay (n : ℕ) : Matrix β β F2 :=
  if h : n < S.T then S.layer ⟨n, h⟩ else 1

/-- The product of the layers before time `n`. -/
def prop : ℕ → Matrix β β F2
  | 0 => 1
  | n + 1 => S.lay n * prop n

/-- The data errors of slot `n`. -/
def dataErr (f : S.Mech → F2) (n : ℕ) : Matrix β ι F2 :=
  fun b q => if h : n < S.T + 2 then f (.inl (⟨n, h⟩, b, q)) else 0

/-- The readout flips of round `n`. -/
def roErr (f : S.Mech → F2) (n : ℕ) : Matrix β κ F2 :=
  fun b j => if h : n < S.T + 1 then f (.inr (⟨n, h⟩, b, j)) else 0

/-- The accumulated errors of the sector at time `n`. -/
def xErr (f : S.Mech → F2) : ℕ → Matrix β ι F2
  | 0 => S.dataErr f 0
  | n + 1 => S.lay n * xErr f n + S.dataErr f (n + 1)

/-- The syndrome of a block vector. -/
def syn (x : Matrix β ι F2) : Matrix β κ F2 :=
  x * S.checkᵀ

omit [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg]
  [DecidableEq Lg] in
theorem syn_add (x y : Matrix β ι F2) : S.syn (x + y) = S.syn x + S.syn y :=
  Matrix.add_mul _ _ _

omit [DecidableEq β] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem syn_mul (A : Matrix β β F2) (x : Matrix β ι F2) : S.syn (A * x) = A * S.syn x :=
  Matrix.mul_assoc _ _ _

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
theorem dataErr_add (f f' : S.Mech → F2) (n : ℕ) :
    S.dataErr (f + f') n = S.dataErr f n + S.dataErr f' n := by
  funext b q
  simp only [dataErr, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
theorem roErr_add (f f' : S.Mech → F2) (n : ℕ) :
    S.roErr (f + f') n = S.roErr f n + S.roErr f' n := by
  funext b q
  simp only [roErr, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
theorem dataErr_smul (a : F2) (f : S.Mech → F2) (n : ℕ) :
    S.dataErr (a • f) n = a • S.dataErr f n := by
  funext b q
  simp only [dataErr, Pi.smul_apply, Matrix.smul_apply]
  split_ifs <;> simp

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] in
theorem roErr_smul (a : F2) (f : S.Mech → F2) (n : ℕ) :
    S.roErr (a • f) n = a • S.roErr f n := by
  funext b q
  simp only [roErr, Pi.smul_apply, Matrix.smul_apply]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem xErr_add (f f' : S.Mech → F2) (n : ℕ) :
    S.xErr (f + f') n = S.xErr f n + S.xErr f' n := by
  induction n with
  | zero => exact S.dataErr_add f f' 0
  | succ n ih =>
    simp only [xErr, ih, S.dataErr_add, Matrix.mul_add]
    abel

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem xErr_smul (a : F2) (f : S.Mech → F2) (n : ℕ) :
    S.xErr (a • f) n = a • S.xErr f n := by
  induction n with
  | zero => exact S.dataErr_smul a f 0
  | succ n ih =>
    simp only [xErr, ih, S.dataErr_smul, Matrix.mul_smul, smul_add]

/-- The records flipped by a fault configuration. -/
def faultFun (f : S.Mech → F2) : S.Meas → F2 :=
  Sum.elim (fun p => (S.syn (S.xErr f p.1) + S.roErr f p.1) p.2.1 p.2.2)
    (fun p => S.xErr f (S.T + 1) p.1 p.2)

/-- `faultFun` as a linear map. -/
def faultLin : (S.Mech → F2) →ₗ[F2] (S.Meas → F2) where
  toFun := S.faultFun
  map_add' f f' := by
    funext m
    rcases m with p | p <;>
      simp [faultFun, S.xErr_add, S.roErr_add, S.syn_add, add_add_add_comm]
  map_smul' a f := by
    funext m
    rcases m with p | p <;>
      simp [faultFun, S.xErr_smul, S.roErr_smul, syn, Matrix.smul_mul, mul_add]

/-- The syndrome at time `n` read off the record: the outcomes of round `n` for `n ≤ T`, the
checks recomputed from the final transversal measurement for `n = T + 1`. -/
def vsyn (z : S.Meas → F2) (n : ℕ) : Matrix β κ F2 :=
  if h : n < S.T + 1 then Matrix.of fun b j => z (.inl (⟨n, h⟩, b, j))
  else S.syn (Matrix.of fun b q => z (.inr (b, q)))

/-- Whether the detector at time `t` on block `b` exists. -/
def active (t : ℕ) (b : β) : Prop :=
  (t = 0 → S.frameBlk b = false) ∧ (t = S.T + 1 → S.measBlk b = true)

instance (t : ℕ) (b : β) : Decidable (S.active t b) := by
  unfold active; infer_instance

/-- The detectors as parities of the record. -/
def detFun (z : S.Meas → F2) : S.Det → F2 := fun d =>
  if S.active d.1 d.2.1 then
    (S.vsyn z d.1 + if d.1.val = 0 then 0 else S.lay (d.1.val - 1) * S.vsyn z (d.1.val - 1))
      d.2.1 d.2.2
  else 0

omit [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg]
  [DecidableEq Lg] in
theorem vsyn_add (z z' : S.Meas → F2) (n : ℕ) :
    S.vsyn (z + z') n = S.vsyn z n + S.vsyn z' n := by
  by_cases h : n < S.T + 1
  · simp only [vsyn, h, ↓reduceDIte]; ext b j; rfl
  · simp only [vsyn, h, ↓reduceDIte]; rw [← S.syn_add]; congr 1

omit [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg]
  [DecidableEq Lg] in
theorem vsyn_smul (a : F2) (z : S.Meas → F2) (n : ℕ) :
    S.vsyn (a • z) n = a • S.vsyn z n := by
  by_cases h : n < S.T + 1
  · simp only [vsyn, h, ↓reduceDIte]; ext b j; rfl
  · simp only [vsyn, h, ↓reduceDIte, syn]
    rw [← Matrix.smul_mul]; congr 1

/-- `detFun` as a linear map. -/
def detLin : (S.Meas → F2) →ₗ[F2] (S.Det → F2) where
  toFun := S.detFun
  map_add' z z' := by
    funext d
    simp only [detFun, S.vsyn_add, Pi.add_apply]
    split_ifs <;> simp [Matrix.mul_add, add_add_add_comm]
  map_smul' a z := by
    funext d
    simp only [detFun, S.vsyn_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [Matrix.mul_smul, smul_eq_mul, mul_add]

/-- The outputs: `logical ℓ · y_b` on the measured blocks. -/
def outLin : (S.Meas → F2) →ₗ[F2] (β × Lg → F2) where
  toFun z o := if S.measBlk o.1 then ∑ q, S.logical o.2 q * z (.inr (o.1, q)) else 0
  map_add' z z' := by
    funext o
    simp only [Pi.add_apply]
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' a z := by
    funext o
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

/-- The fault configuration of a frame configuration: errors at time `0` on the frame blocks. -/
def frameEmbed : (S.Frame → F2) →ₗ[F2] (S.Mech → F2) where
  toFun g := Sum.elim
    (fun p => if h : p.1.val = 0 ∧ S.frameBlk p.2.1 = true then g (⟨p.2.1, h.2⟩, p.2.2) else 0)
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

/-! ### The detectors flipped by a fault configuration -/

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem vsyn_faultFun (f : S.Mech → F2) {n : ℕ} (hn : n ≤ S.T + 1) :
    S.vsyn (S.faultFun f) n = S.syn (S.xErr f n) + S.roErr f n := by
  by_cases h : n < S.T + 1
  · simp only [vsyn, h, ↓reduceDIte]; ext b j; rfl
  · have hn' : n = S.T + 1 := by omega
    subst hn'
    have hro : S.roErr f (S.T + 1) = 0 := by
      funext b j; simp [roErr]
    simp only [vsyn, h, ↓reduceDIte]
    rw [hro, add_zero]
    rfl

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- **The detectors flipped by a fault configuration.** The detector at time `t` on block `b`
and check `j` sees the data errors of slot `t`, the readout flips of round `t` and the readout
flips of round `t - 1` carried by the layer. -/
theorem detFun_faultFun (f : S.Mech → F2) (d : S.Det) :
    S.detFun (S.faultFun f) d =
      if S.active d.1 d.2.1 then
        (S.syn (S.dataErr f d.1) + S.roErr f d.1 +
          if d.1.val = 0 then 0 else S.lay (d.1.val - 1) * S.roErr f (d.1.val - 1)) d.2.1 d.2.2
      else 0 := by
  obtain ⟨⟨t, ht⟩, b, j⟩ := d
  simp only [detFun]
  split_ifs with ha h0
  · subst h0
    rw [S.vsyn_faultFun f (by omega), add_zero, add_zero]
    rfl
  · obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [S.vsyn_faultFun f (by omega), S.vsyn_faultFun f (by omega)]
    simp only [xErr, S.syn_add, S.syn_mul, Matrix.mul_add]
    rw [add_add_add_cancel_of_F2]
  · rfl

/-! ### The record model -/

/-- **The affine record model of the sector**: reference record `0`, frame flips the records of
the frame errors, detectors and outputs as above. -/
def recordModel : RecordModel S.Meas S.Frame S.Det (β × Lg) S.Mech where
  ref := 0
  frame := LinearMap.toMatrix' (S.faultLin ∘ₗ S.frameEmbed)
  fault := LinearMap.toMatrix' S.faultLin
  det := LinearMap.toMatrix' S.detLin
  out := LinearMap.toMatrix' S.outLin
  det_ref := mulVec_zero _
  det_frame g := by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    funext d
    change S.detFun (S.faultFun (S.frameEmbed g)) d = 0
    rw [detFun_faultFun]
    split_ifs with ha h0
    · obtain ⟨⟨t, ht⟩, b, j⟩ := d
      simp only at h0 ha
      subst h0
      have hb : S.frameBlk b = false := ha.1 rfl
      have hd : S.dataErr (S.frameEmbed g) 0 b = 0 := by
        funext q
        simp [dataErr, frameEmbed, hb]
      have hr : S.roErr (S.frameEmbed g) 0 b = 0 := by
        funext q
        simp [roErr, frameEmbed]
      simp only [Matrix.add_apply, syn, Matrix.mul_apply, hd, hr]
      simp
    · have hd : S.dataErr (S.frameEmbed g) d.1 = 0 := by
        funext b q
        simp only [dataErr, frameEmbed, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
        split_ifs with h1 h2
        · exact (h0 h2.1).elim
        · rfl
        · rfl
      have hr : ∀ n, S.roErr (S.frameEmbed g) n = 0 := by
        intro n
        funext b q
        simp [roErr, frameEmbed]
      simp [hd, hr, syn]
    · rfl

omit [Fintype Lg] [DecidableEq Lg] in
theorem fault_mulVec (f : S.Mech → F2) : S.recordModel.fault *ᵥ f = S.faultFun f :=
  LinearMap.toMatrix'_mulVec _ _

theorem problem_H_mulVec_apply (f : S.Mech → F2) (d : S.Det) :
    (S.recordModel.problem.H *ᵥ f) d =
      if S.active d.1 d.2.1 then
        (S.syn (S.dataErr f d.1) + S.roErr f d.1 +
          if d.1.val = 0 then 0 else S.lay (d.1.val - 1) * S.roErr f (d.1.val - 1)) d.2.1 d.2.2
      else 0 := by
  rw [RecordModel.problem_H_mulVec, fault_mulVec]
  change (LinearMap.toMatrix' S.detLin *ᵥ _) d = _
  rw [LinearMap.toMatrix'_mulVec]
  exact S.detFun_faultFun f d

omit [Fintype Lg] [DecidableEq Lg] in
theorem out_mulVec (z : S.Meas → F2) (o : β × Lg) :
    (S.recordModel.out *ᵥ z) o =
      if S.measBlk o.1 then ∑ q, S.logical o.2 q * z (.inr (o.1, q)) else 0 := by
  change (LinearMap.toMatrix' S.outLin *ᵥ z) o = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

/-! ### The transversal distance property -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- Errors injected only at time `0` are carried by the product of the layers. -/
theorem xErr_eq_prop_of (f : S.Mech → F2) (hf : ∀ n, 1 ≤ n → S.dataErr f n = 0) (n : ℕ) :
    S.xErr f n = S.prop n * S.dataErr f 0 := by
  induction n with
  | zero => simp [xErr, prop]
  | succ n ih => rw [xErr, ih, hf (n + 1) (by omega), add_zero, prop, Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- The accumulated errors on qubit `q` come from faults on qubit `q` only (transversality, the
per-block spread `t = 1`). -/
theorem xErr_apply_eq_zero (f : S.Mech → F2) (q : ι)
    (hq : ∀ (u : Fin (S.T + 2)) (b : β), f (.inl (u, b, q)) = 0) (n : ℕ) (b : β) :
    S.xErr f n b q = 0 := by
  have hd : ∀ m (c : β), S.dataErr f m c q = 0 := by
    intro m c
    simp only [dataErr]
    split_ifs <;> simp [hq]
  induction n generalizing b with
  | zero => exact hd 0 b
  | succ n ih =>
    simp only [xErr, Matrix.add_apply, Matrix.mul_apply, ih, mul_zero, sum_const_zero, zero_add,
      hd]

/-- On undetected fault configurations, the syndrome discrepancy is carried by the layers:
`syn(x_n) + r_n = prop n · (syn(x_0) + r_0)` for `n ≤ T`. -/
theorem syn_discrepancy (f : S.Mech → F2) (hH : S.recordModel.problem.H *ᵥ f = 0) {n : ℕ}
    (hn : n ≤ S.T) :
    S.syn (S.xErr f n) + S.roErr f n = S.prop n * (S.syn (S.xErr f 0) + S.roErr f 0) := by
  induction n with
  | zero => simp [prop]
  | succ n ih =>
    have hdet : S.syn (S.dataErr f (n + 1)) + S.roErr f (n + 1) + S.lay n * S.roErr f n = 0 := by
      funext b j
      have := congrFun hH (⟨n + 1, by omega⟩, b, j)
      rw [problem_H_mulVec_apply] at this
      have ha : S.active (n + 1) b := ⟨fun h => by omega, fun h => by omega⟩
      simpa [ha] using this
    rw [prop, Matrix.mul_assoc, ← ih (by omega), xErr, S.syn_add, S.syn_mul, Matrix.mul_add,
      add_assoc, (sub_eq_zero.1 ((ZModModule.sub_eq_add _ _).trans hdet))]

/-- On the measured blocks, the syndrome of the final accumulated errors is the initial syndrome
discrepancy carried by all layers. -/
theorem syn_final (f : S.Mech → F2) (hH : S.recordModel.problem.H *ᵥ f = 0) (b : β)
    (hb : S.measBlk b = true) (j : κ) :
    S.syn (S.xErr f (S.T + 1)) b j =
      (S.prop (S.T + 1) * (S.syn (S.xErr f 0) + S.roErr f 0)) b j := by
  have hlay : S.lay S.T = 1 := by simp [lay]
  have hdet : (S.syn (S.dataErr f (S.T + 1)) + S.roErr f (S.T + 1) +
      S.lay S.T * S.roErr f S.T) b j = 0 := by
    have := congrFun hH (⟨S.T + 1, by omega⟩, b, j)
    rw [problem_H_mulVec_apply] at this
    have ha : S.active (S.T + 1) b := ⟨fun h => by omega, fun _ => hb⟩
    simpa [ha] using this
  have hro : S.roErr f (S.T + 1) = 0 := by funext b j; simp [roErr]
  rw [hro, add_zero, hlay, Matrix.one_mul] at hdet
  have hd := congrFun (congrFun (S.syn_discrepancy f hH (le_refl S.T)) b) j
  rw [prop, hlay, Matrix.one_mul,
    show S.xErr f (S.T + 1) = S.lay S.T * S.xErr f S.T + S.dataErr f (S.T + 1) from rfl, hlay,
    Matrix.one_mul, S.syn_add, ← hd]
  simp only [Matrix.add_apply] at hdet ⊢
  rw [← add_zero (S.syn (S.xErr f S.T) b j + S.syn (S.dataErr f (S.T + 1)) b j), ← hdet]
  have h2 := ZModModule.add_self (S.syn (S.dataErr f (S.T + 1)) b j)
  calc S.syn (S.xErr f S.T) b j + S.syn (S.dataErr f (S.T + 1)) b j +
        (S.syn (S.dataErr f (S.T + 1)) b j + S.roErr f S.T b j)
      = S.syn (S.xErr f S.T) b j + S.roErr f S.T b j +
        (S.syn (S.dataErr f (S.T + 1)) b j + S.syn (S.dataErr f (S.T + 1)) b j) := by ring
    _ = _ := by rw [h2, add_zero]

/-- On the blocks without frame variables the first round is deterministic: the initial syndrome
discrepancy vanishes there. -/
theorem syn_initial (f : S.Mech → F2) (hH : S.recordModel.problem.H *ᵥ f = 0) (b : β)
    (hb : S.frameBlk b = false) (j : κ) :
    (S.syn (S.xErr f 0) + S.roErr f 0) b j = 0 := by
  have := congrFun hH (⟨0, by omega⟩, b, j)
  rw [problem_H_mulVec_apply] at this
  have ha : S.active 0 b := ⟨fun _ => hb, fun h => by omega⟩
  simpa [ha, xErr] using this

omit [Fintype Lg] [DecidableEq Lg] in
theorem frameLogical_mulVec (g : S.Frame → F2) :
    S.recordModel.frameLogical *ᵥ g = S.recordModel.out *ᵥ S.faultFun (S.frameEmbed g) := by
  rw [RecordModel.frameLogical, ← mulVec_mulVec]
  congr 1
  exact LinearMap.toMatrix'_mulVec _ _

omit [Fintype Lg] [DecidableEq Lg] in
/-- The output flips of the frame variable at qubit `q` of frame block `c`. -/
theorem frameLogical_single (c : {b : β // S.frameBlk b = true}) (q : ι) (o : β × Lg) :
    (S.recordModel.frameLogical *ᵥ Pi.single (c, q) 1) o =
      if S.measBlk o.1 then S.logical o.2 q * S.prop (S.T + 1) o.1 c else 0 := by
  rw [frameLogical_mulVec, out_mulVec]
  split_ifs with hb
  · have hx := S.xErr_eq_prop_of (S.frameEmbed (Pi.single (c, q) 1)) (fun n hn => by
      funext b q'
      simp only [dataErr, frameEmbed, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> simp_all
      omega) (S.T + 1)
    have hd : ∀ b q', S.dataErr (S.frameEmbed (Pi.single (c, q) 1)) 0 b q' =
        if b = c.val ∧ q' = q then 1 else 0 := by
      intro b q'
      simp only [dataErr, frameEmbed, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
      by_cases hbc : b = c.val
      · subst hbc
        simp [c.property, Pi.single_apply]
      · have : ∀ h : S.frameBlk b = true, ((⟨b, h⟩ : {b // S.frameBlk b = true}), q') ≠ (c, q) :=
          fun h hh => hbc (congrArg Subtype.val (Prod.mk.inj hh).1)
        by_cases hfb : S.frameBlk b = true
        · simp [hfb, hbc, this hfb]
        · simp [hfb, hbc]
    simp only [faultFun, Sum.elim_inr, hx, Matrix.mul_apply, hd]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single c.val]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro q' _ hq'
      simp [hq']
    · simp
  · rfl

/-- **The transversal distance property, qubit form** (Zhou et al., arXiv:2406.17653v2, SI Lemma
*transversal* with `t = 1` and Lemma *trivial_action*, both cases): if the code has distance `d`
for the measured logical representatives (`hdist`) and these are linearly independent, the data
faults of every logical fault configuration of the sector sit on at least `d` distinct qubit
positions `q` of a block, counted once over all blocks and times: every set `Q` containing those
positions has at least `d` elements. This is the form in which correlated faults acting on qubit
`q` of several blocks (as the faults of a transversal two-qubit gate) still count once.

The proof sums the final errors of the measured blocks with the coefficients of a reliable
output parity. The detectors force the syndrome of this sum to be the initial syndrome
discrepancy carried by the layers; on blocks without frame variables it vanishes, and on frame
blocks the coefficients of the carried discrepancy vanish because the parity is reliable. The sum
is thus an undetected logical operator of the code, and it is supported on the qubit positions
that carry a data fault. -/
theorem dist_le_card_of_dataQubits {d : ℕ}
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ) (f : S.Mech → F2)
    (hf : S.recordModel.problem.IsLogical f) (Q : Finset ι)
    (hQ : ∀ (u : Fin (S.T + 2)) (b : β) (q : ι), f (.inl (u, b, q)) ≠ 0 → q ∈ Q) : d ≤ #Q := by
  obtain ⟨hH, hL⟩ := hf
  obtain ⟨c, hc⟩ : ∃ c : S.recordModel.ReliableParity,
      (S.recordModel.problem.L *ᵥ f) c ≠ 0 := by
    by_contra h
    push Not at h
    exact hL (funext h)
  rw [RecordModel.problem_L_mulVec, fault_mulVec] at hc
  set X := S.xErr f (S.T + 1)
  set a : Lg → β → F2 := fun ℓ b => if S.measBlk b then c.val (b, ℓ) else 0
  set v : Lg → ι → F2 := fun ℓ q => ∑ b, a ℓ b * X b q
  -- the reliable parity, evaluated on the faults
  have hval : c.val ⬝ᵥ (S.recordModel.out *ᵥ S.faultFun f) = ∑ ℓ, S.logical ℓ ⬝ᵥ v ℓ := by
    simp only [dotProduct, out_mulVec, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [v, a, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp only [faultFun, Matrix.add_apply, Sum.elim_inr, mul_sum, X]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [mul_zero, zero_mul, sum_const_zero, X]
  -- reliability: the coefficients carried to each frame block vanish
  have hrel : ∀ (cf : {b : β // S.frameBlk b = true}) ℓ,
      ∑ b, a ℓ b * S.prop (S.T + 1) b cf = 0 := by
    intro cf
    have hzero : ∑ ℓ, (∑ b, a ℓ b * S.prop (S.T + 1) b cf) • S.logical ℓ = 0 := by
      funext q
      have h1 : c.val ⬝ᵥ (S.recordModel.frameLogical *ᵥ Pi.single (cf, q) 1) = 0 := by
        rw [dotProduct_mulVec, c.property, zero_dotProduct]
      rw [Pi.zero_apply, ← h1, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, frameLogical_single, a]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    exact fun ℓ => (Fintype.linearIndependent_iff.1 hind) _ hzero ℓ
  -- the summed final errors are undetected by the code
  have hsyn : ∀ ℓ, S.check *ᵥ v ℓ = 0 := by
    intro ℓ
    funext j
    have hrow : ∀ b, a ℓ b * S.syn X b j =
        a ℓ b * (S.prop (S.T + 1) * (S.syn (S.xErr f 0) + S.roErr f 0)) b j := by
      intro b
      by_cases hb : S.measBlk b = true
      · rw [S.syn_final f hH b hb j]
      · simp [a, hb]
    have : (S.check *ᵥ v ℓ) j = ∑ b, a ℓ b * S.syn X b j := by
      simp only [mulVec, dotProduct, v, syn, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => by ring
    rw [this, Finset.sum_congr rfl fun b _ => hrow b, Pi.zero_apply]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun cb _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    by_cases hcb : S.frameBlk cb = true
    · have := hrel ⟨cb, hcb⟩ ℓ
      simp only at this
      rw [show ∑ b, a ℓ b * S.prop (S.T + 1) b cb = 0 from this, zero_mul]
    · rw [S.syn_initial f hH cb (by simpa using hcb) j, mul_zero]
  -- some logical sees the summed errors
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, S.logical ℓ ⬝ᵥ v ℓ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (by rw [hval]; exact Finset.sum_eq_zero fun ℓ _ => h ℓ)
  refine (hdist (v ℓ) (hsyn ℓ) ℓ hℓ).trans ?_
  -- weight: the summed errors live on qubit positions carrying a data fault
  rw [← F2.card_support]
  refine Finset.card_le_card fun q hq => ?_
  have hvq : v ℓ q ≠ 0 := F2.mem_support.1 hq
  by_contra hno
  apply hvq
  have hzero : ∀ (u : Fin (S.T + 2)) (b : β), f (.inl (u, b, q)) = 0 := fun u b => by
    by_contra hfu
    exact hno (hQ u b q hfu)
  simp only [v, X, S.xErr_apply_eq_zero f q hzero, mul_zero, Finset.sum_const_zero]

/-- **The transversal distance property** (Zhou et al., arXiv:2406.17653v2, SI Lemma
*transversal* with `t = 1` and Lemma *trivial_action*, both cases): if the code has distance `d`
for the measured logical representatives (`hdist`) and these are linearly independent, every
logical fault configuration of the sector has weight at least `d`
(`SectorCircuit.dist_le_card_of_dataQubits`). -/
theorem dist_spread {d : ℕ}
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ) (f : S.Mech → F2)
    (hf : S.recordModel.problem.IsLogical f) : d ≤ 1 * hammingNorm f := by
  rw [one_mul]
  refine (S.dist_le_card_of_dataQubits hdist hind f hf ((F2.support f).biUnion
    (Sum.elim (fun p => {p.2.2}) fun _ => ∅)) fun u b q hf => ?_).trans ?_
  · exact Finset.mem_biUnion.2 ⟨.inl (u, b, q), F2.mem_support.2 hf, by simp⟩
  · rw [← F2.card_support]
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ μ ∈ F2.support f, #((Sum.elim (fun p => {p.2.2}) fun _ => ∅ :
          S.Mech → Finset ι) μ)
        ≤ ∑ _μ ∈ F2.support f, 1 := Finset.sum_le_sum fun μ _ => by
          rcases μ with p | p <;> simp
      _ = #(F2.support f) := by simp

/-! ### The degree of the adjacency graph -/

/-- A fault flips detector `d` only if it is a data error of slot `d.1` on block `d.2.1` at a
qubit of check `d.2.2`, a readout flip of round `d.1` on block `d.2.1`, or a readout flip of round
`d.1 - 1` on a block that the layer couples to `d.2.1`. -/
theorem H_ne_zero_cases (d : S.Det) (μ : S.Mech) (h : S.recordModel.problem.H d μ ≠ 0) :
    (∃ q, S.check d.2.2 q ≠ 0 ∧ μ = .inl (d.1, d.2.1, q)) ∨
      (∃ s : Fin (S.T + 1), (s : ℕ) = d.1 ∧ μ = .inr (s, d.2.1, d.2.2)) ∨
      (∃ (s : Fin (S.T + 1)) (c : β), (s : ℕ) + 1 = d.1 ∧ S.lay s d.2.1 c ≠ 0 ∧
        μ = .inr (s, c, d.2.2)) := by
  have hentry : S.recordModel.problem.H d μ = (S.recordModel.problem.H *ᵥ Pi.single μ 1) d := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [hentry, problem_H_mulVec_apply] at h
  obtain ⟨⟨t, ht⟩, b, j⟩ := d
  simp only at h ⊢
  split_ifs at h with ha h0
  · simp only [Matrix.add_apply] at h
    by_cases h1 : S.syn (S.dataErr (Pi.single μ 1) t) b j = 0
    · rw [h1, zero_add] at h
      right; left
      simp only [roErr] at h
      split_ifs at h with hlt
      · refine ⟨⟨t, hlt⟩, rfl, ?_⟩
        by_contra hne
        exact h (by simp [Ne.symm hne])
      · exact absurd rfl h
    · left
      obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      simp only [dataErr, ht, ↓reduceDIte] at hq
      refine ⟨q, right_ne_zero_of_mul hq, ?_⟩
      by_contra hne
      exact hq (by simp [Ne.symm hne])
  · simp only [Matrix.add_apply] at h
    by_cases h1 : S.syn (S.dataErr (Pi.single μ 1) t) b j = 0
    · rw [h1, zero_add] at h
      by_cases h2 : S.roErr (Pi.single μ 1) t b j = 0
      · rw [h2, zero_add] at h
        right; right
        obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        simp only [roErr] at hc
        split_ifs at hc with hlt
        · refine ⟨⟨t - 1, hlt⟩, c, by simp; omega, left_ne_zero_of_mul hc, ?_⟩
          by_contra hne
          exact hc (by simp [Ne.symm hne])
        · exact absurd (mul_zero _) hc
      · right; left
        simp only [roErr] at h2
        split_ifs at h2 with hlt
        · refine ⟨⟨t, hlt⟩, rfl, ?_⟩
          by_contra hne
          exact h2 (by simp [Ne.symm hne])
        · exact absurd rfl h2
    · left
      obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      simp only [dataErr, ht, ↓reduceDIte] at hq
      refine ⟨q, right_ne_zero_of_mul hq, ?_⟩
      by_contra hne
      exact hq (by simp [Ne.symm hne])
  · exact absurd rfl h

variable {a : ℕ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem card_lay_row_le (ha : 1 ≤ a) (hl : ∀ n, (S.layer n).RowWeightLe a) (n : ℕ) (b : β) :
    #{c | S.lay n b c ≠ 0} ≤ a := by
  unfold lay
  split_ifs with h
  · exact hl ⟨n, h⟩ b
  · refine (Finset.card_le_one.2 fun x hx y hy => ?_).trans ha
    simp only [Matrix.one_apply] at hx hy
    simp_all

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem card_lay_col_le (ha : 1 ≤ a) (hl : ∀ n, (S.layer n).ColWeightLe a) (n : ℕ) (c : β) :
    #{b | S.lay n b c ≠ 0} ≤ a := by
  unfold lay
  split_ifs with h
  · exact hl ⟨n, h⟩ c
  · refine (Finset.card_le_one.2 fun x hx y hy => ?_).trans ha
    simp only [Matrix.one_apply] at hx hy
    simp_all

/-- Row weight of the detector model: at most `r + 1 + a`. -/
theorem hammingNorm_row_le {r : ℕ} (ha : 1 ≤ a) (hrow : S.check.RowWeightLe r)
    (hl : ∀ n, (S.layer n).RowWeightLe a) (d : S.Det) :
    hammingNorm (S.recordModel.problem.H.row d) ≤ r + 1 + a := by
  obtain ⟨t, b, j⟩ := d
  set A : Finset S.Mech := (univ.filter fun q => S.check j q ≠ 0).image fun q => .inl (t, b, q)
  set R1 : Finset (Fin (S.T + 1) × β) := univ.filter fun p => (p.1 : ℕ) = t ∧ p.2 = b
  set R2 : Finset (Fin (S.T + 1) × β) :=
    univ.filter fun p => (p.1 : ℕ) + 1 = t ∧ S.lay p.1 b p.2 ≠ 0
  have hsub : (univ.filter fun μ => S.recordModel.problem.H.row (t, b, j) μ ≠ 0) ⊆
      A ∪ (R1 ∪ R2).image fun p => .inr (p.1, p.2, j) := by
    intro μ hμ
    replace hμ : S.recordModel.problem.H (t, b, j) μ ≠ 0 := (Finset.mem_filter.1 hμ).2
    rcases S.H_ne_zero_cases _ μ hμ with ⟨q, hq, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, c, hs, hc, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, by simpa using hq, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(s, b), Finset.mem_union_left _ (by simp [R1, hs]), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(s, c), Finset.mem_union_right _ (by simp [R2, hs, hc]), rfl⟩)
  have hA : #A ≤ r := Finset.card_image_le.trans (hrow j)
  have hR1 : #R1 ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact Prod.ext (Fin.ext (by omega)) (hx.2.trans hy.2.symm)
  have hR2 : #R2 ≤ a := by
    refine (Finset.card_le_card_of_injOn (fun p => p.2) (t := univ.filter fun c =>
      S.lay ((t : ℕ) - 1) b c ≠ 0) ?_ ?_).trans (S.card_lay_row_le ha hl _ b)
    · intro p hp
      simp only [R2, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [show (t : ℕ) - 1 = p.1 by omega]
      exact hp.2
    · intro x hx y hy hxy
      simp only [R2, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      exact Prod.ext (Fin.ext (by omega)) hxy
  calc hammingNorm (S.recordModel.problem.H.row (t, b, j))
      ≤ #(A ∪ (R1 ∪ R2).image fun p => (.inr (p.1, p.2, j) : S.Mech)) := Finset.card_le_card hsub
    _ ≤ #A + #(R1 ∪ R2) := (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _)
    _ ≤ r + (1 + a) := Nat.add_le_add hA ((Finset.card_union_le _ _).trans (Nat.add_le_add hR1 hR2))
    _ = r + 1 + a := by ring

/-- Column weight of the detector model: at most `max c (a + 1)`. -/
theorem hammingNorm_col_le {c : ℕ} (ha : 1 ≤ a) (hcol : S.check.ColWeightLe c)
    (hl : ∀ n, (S.layer n).ColWeightLe a) (μ : S.Mech) :
    hammingNorm (S.recordModel.problem.H.col μ) ≤ max c (a + 1) := by
  rcases μ with ⟨u, cb, q⟩ | ⟨s, cb, j⟩
  · have hsub : (univ.filter fun d => S.recordModel.problem.H.col (.inl (u, cb, q)) d ≠ 0) ⊆
        (univ.filter fun j => S.check j q ≠ 0).image fun j => (u, cb, j) := by
      intro d hd
      replace hd : S.recordModel.problem.H d _ ≠ 0 := (Finset.mem_filter.1 hd).2
      rcases S.H_ne_zero_cases d _ hd with ⟨q', hq, he⟩ | ⟨s, -, he⟩ | ⟨s, c', -, -, he⟩
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact Finset.mem_image.2 ⟨d.2.2, by simpa using hq, rfl⟩
      · exact absurd he (by simp)
      · exact absurd he (by simp)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      ((hcol q).trans (le_max_left _ _)))
  · set C1 : Finset (Fin (S.T + 2) × β) := univ.filter fun p => (p.1 : ℕ) = s ∧ p.2 = cb
    set C2 : Finset (Fin (S.T + 2) × β) :=
      univ.filter fun p => (p.1 : ℕ) = s + 1 ∧ S.lay s p.2 cb ≠ 0
    have hsub : (univ.filter fun d => S.recordModel.problem.H.col (.inr (s, cb, j)) d ≠ 0) ⊆
        (C1 ∪ C2).image fun p => (p.1, p.2, j) := by
      intro d hd
      replace hd : S.recordModel.problem.H d _ ≠ 0 := (Finset.mem_filter.1 hd).2
      rcases S.H_ne_zero_cases d _ hd with ⟨q', -, he⟩ | ⟨s', hs, he⟩ | ⟨s', c', hs, hc, he⟩
      · exact absurd he (by simp)
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact Finset.mem_image.2 ⟨(d.1, d.2.1), Finset.mem_union_left _ (by simp [C1, hs]),
          rfl⟩
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact Finset.mem_image.2 ⟨(d.1, d.2.1), Finset.mem_union_right _
          (by simp [C2, hc]; omega), rfl⟩
    have hC1 : #C1 ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
      simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact Prod.ext (Fin.ext (by omega)) (hx.2.trans hy.2.symm)
    have hC2 : #C2 ≤ a := by
      refine (Finset.card_le_card_of_injOn (fun p => p.2) (t := univ.filter fun b =>
        S.lay s b cb ≠ 0) ?_ ?_).trans (S.card_lay_col_le ha hl _ cb)
      · intro p hp
        simp only [C2, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
        simpa using hp.2
      · intro x hx y hy hxy
        simp only [C2, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        exact Prod.ext (Fin.ext (by omega)) hxy
    calc hammingNorm (S.recordModel.problem.H.col (.inr (s, cb, j)))
        ≤ #((C1 ∪ C2).image fun p => ((p.1, p.2, j) : S.Det)) := Finset.card_le_card hsub
      _ ≤ #C1 + #C2 := Finset.card_image_le.trans (Finset.card_union_le _ _)
      _ ≤ 1 + a := Nat.add_le_add hC1 hC2
      _ ≤ max c (a + 1) := by omega

instance (S : SectorCircuit β ι κ Lg) : DecidableRel S.recordModel.problem.adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

/-- **Degree bound.** Checks of row weight `≤ r` and column weight `≤ c` and layers of row and
column weight `≤ a` give adjacency degree at most `(r + a) · max c (a + 1)`. -/
theorem degree_le {r c : ℕ} (ha : 1 ≤ a) (hrow : S.check.RowWeightLe r)
    (hcol : S.check.ColWeightLe c) (hlr : ∀ n, (S.layer n).RowWeightLe a)
    (hlc : ∀ n, (S.layer n).ColWeightLe a) (μ : S.Mech) :
    (S.recordModel.problem.adjGraph.neighborFinset μ).card ≤ (r + a) * max c (a + 1) := by
  have := S.recordModel.problem.degree_adjGraph_le (r := r + 1 + a) (c := max c (a + 1))
    (S.hammingNorm_row_le ha hrow hlr) (S.hammingNorm_col_le ha hcol hlc) μ
  simpa [show r + 1 + a - 1 = r + a by omega] using this

/-! ### The `AFTModel` and the total-variation theorem of the sector -/

/-- **The `AFTModel` of the sector**, with `t = 1` and `dist_spread` proved
(`SectorCircuit.dist_spread`). -/
def aftModel {d r c : ℕ} (hd : 0 < d) (ha : 1 ≤ a) (hrow : S.check.RowWeightLe r)
    (hcol : S.check.ColWeightLe c) (hlr : ∀ n, (S.layer n).RowWeightLe a)
    (hlc : ∀ n, (S.layer n).ColWeightLe a)
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ) :
    AFTModel S.Det S.recordModel.ReliableParity S.Mech :=
  S.recordModel.aftModel d 1 ((r + a) * max c (a + 1)) hd one_pos
    (fun f hf => S.dist_spread hdist hind f hf)
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    (S.degree_le ha hrow hcol hlr hlc)

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, total-variation form, for one Pauli sector
of a non-adaptive transversal CNOT circuit on a CSS code of distance `d`** (with `t = 1`, all
hypotheses of the printed theorem other than the circuit class discharged). With checks of row
weight `≤ r` and column weight `≤ c`, layers of row and column weight `≤ a` (`a = 2` for
transversal CNOT layers), local stochastic noise of rate `p < (121/144) p₀`,
`p₀ = zhouThreshold (max c (a + 1)) (r + a)`, and a minimum-weight decoder, the decoded output
distribution of the sector is within `|faults| / (4 e (max c (a + 1)) (r + a)) · (p/p₀)^{d/2}` of
the ideal one in total variation. -/
theorem tvDist_le_zhou {d r c : ℕ} (hd : 0 < d) (ha : 1 ≤ a) (hrow : S.check.RowWeightLe r)
    (hcol : S.check.ColWeightLe c) (hlr : ∀ n, (S.layer n).RowWeightLe a)
    (hlc : ∀ n, (S.layer n).ColWeightLe a)
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ)
    {dec : Decoder S.recordModel.problem} (hdec : dec.IsMinWeight)
    {w : Finset S.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max c (a + 1)) (r + a)) :
    tvDist (S.recordModel.noisyDist w dec.decode) S.recordModel.idealDist ≤
      (Fintype.card S.Mech : ℝ) / (4 * Real.exp 1 * ((max c (a + 1) : ℕ) : ℝ) * ((r + a : ℕ) : ℝ)) *
        (p / zhouThreshold (max c (a + 1)) (r + a)) ^ ((d : ℝ) / 2) := by
  have h := S.recordModel.tvDist_le_zhou (d := d) (t := 1) (c := max c (a + 1)) (r := r + a)
    (le_max_of_le_right (by omega)) (by omega) hd one_pos
    (fun f hf => S.dist_spread hdist hind f hf)
    (fun μ => (S.degree_le ha hrow hcol hlr hlc μ).trans
      (show (r + a) * max c (a + 1) ≤ 48 * max c (a + 1) * (r + a) by
        nlinarith [Nat.zero_le ((r + a) * max c (a + 1))]))
    hdec hw hp0 hp
  simpa using h

end SectorCircuit

/-! ### The surface-code instance -/

/-- The `X` sector of a non-adaptive circuit of transversal layers on `B` blocks of the unrotated
surface code `surfaceCode m`: `Z` checks, the logical `Z̄` read by transversal `Z` measurement,
frame variables on the blocks initialized in `|+⟩`. -/
def surfaceSector (m B T : ℕ) (layer : Fin T → Matrix (Fin B) (Fin B) F2)
    (plusBlk zMeasBlk : Fin B → Bool) :
    SectorCircuit (Fin B) (SurfaceQubit m) (Fin (surfaceNumZ m)) Unit where
  T := T
  layer := layer
  check := surfaceCodeHZ m
  logical := fun _ => surfaceCodeZLog m
  frameBlk := plusBlk
  measBlk := zMeasBlk

theorem surfaceCodeZLog_ne_zero (m : ℕ) : surfaceCodeZLog m ≠ 0 := by
  intro h
  have := surfaceCodeZLog_dotProduct_xLog m
  rw [h, zero_dotProduct] at this
  exact zero_ne_one this

/-- **Surface-code instance** (Zhou et al., arXiv:2406.17653v2, SI Theorem 11, restricted to
transversal CNOT layers and one sector, with `t = 1` and `d = m + 1`): for layers of row and
column weight `≤ a` (`a = 2` for transversal CNOT layers), the decoded `Z̄` outputs of the `X`
sector are within `|faults| / (4 e (a + 1) (4 + a)) · (p/p₀)^{(m+1)/2}` of the ideal ones in total
variation, `p₀ = zhouThreshold (a + 1) (4 + a)`. -/
theorem surfaceSector_tvDist_le {m B T a : ℕ} (layer : Fin T → Matrix (Fin B) (Fin B) F2)
    (plusBlk zMeasBlk : Fin B → Bool) (ha : 1 ≤ a) (hlr : ∀ n, (layer n).RowWeightLe a)
    (hlc : ∀ n, (layer n).ColWeightLe a)
    {dec : Decoder (surfaceSector m B T layer plusBlk zMeasBlk).recordModel.problem}
    (hdec : dec.IsMinWeight)
    {w : Finset (surfaceSector m B T layer plusBlk zMeasBlk).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (a + 1) (4 + a)) :
    tvDist ((surfaceSector m B T layer plusBlk zMeasBlk).recordModel.noisyDist w dec.decode)
        (surfaceSector m B T layer plusBlk zMeasBlk).recordModel.idealDist ≤
      (Fintype.card (surfaceSector m B T layer plusBlk zMeasBlk).Mech : ℝ) /
          (4 * Real.exp 1 * ((a + 1 : ℕ) : ℝ) * ((4 + a : ℕ) : ℝ)) *
        (p / zhouThreshold (a + 1) (4 + a)) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have hmax : max 2 (a + 1) = a + 1 := max_eq_right (by omega)
  have h := (surfaceSector m B T layer plusBlk zMeasBlk).tvDist_le_zhou (d := m + 1) (r := 4)
    (c := 2) (Nat.succ_pos m) ha (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHZ m)
    hlr hlc (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg u
      rw [Fintype.sum_unique] at hg
      cases u
      rcases smul_eq_zero.1 hg with h0 | h0
      · exact h0
      · exact absurd h0 (surfaceCodeZLog_ne_zero m))
    hdec hw hp0 (by rwa [hmax])
  rw [hmax] at h
  exact h

end AFT
