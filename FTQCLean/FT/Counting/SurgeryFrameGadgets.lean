/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SurgeryFrameSoundness

/-!
# The Pauli-frame form of memory, preparation and readout gadgets

`SurfaceComputation.SurgeryFrame.Circuit` (`FTQCLean.FT.Counting.SurgeryFrameSoundness`) takes,
for each gadget, a frame injection of its discrepancy bits: the form "ideal logical operation
followed by a logical Pauli determined by the discrepancy bits". For the surgery CNOT this form
is derived there from the exact identity. This file derives it for the memory, preparation and
readout gadgets on any logical block (`LatticeSurgery.LogicalBlock`, e.g.
`surfaceLogicalBlock m`), following Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.3
and §8: after recovery the residual Pauli error is a stabilizer times a logical Pauli
`X̄^a Z̄^b`, and the discrepancy bits are `(a, b)`.

* `frameOp`: the logical Pauli `X̄^{x_q} Z̄^{z_q}` of a frame at a patch.
* `residual_mulVec`: a residual `L S` with `S` in the stabilizer acts on the code space as `L`.
* `idleInject`, `idle_decoded`: **memory**: the output of memory rounds with residual class
  `(δ₀, δ₁)` is the input followed by `frameOp` of `idleInject q δ` (the identity is the ideal
  operation).
* `prepZInject`, `prepZ_decoded`; `prepXInject`, `prepX_decoded`: **preparation**: a prepared
  `|0̄⟩` with residual class `(δ₀, δ₁)` is `X̄^{δ₀} |0̄⟩` (`Z̄` acts trivially), a prepared
  `|+̄⟩` is `± Z̄^{δ₁} |+̄⟩`; the injections are the frames erased by `LogicalOp.act` plus
  these Paulis.
* `measProj_mulVec_of_eigen`, `readZ_decoded`, `readX_decoded`, `readFlip`: **readout**: on a
  state carrying the frame `(x, z)` at the patch, the `Z̄` readout of `|c̄⟩` gives `c + x` and the
  `X̄` readout of `|+̄_c⟩` gives `c + z` (the record flips of `LogicalOp.record`); a decoder
  discrepancy `δ` adds `δ` (`readFlip`).
* `inject_zero` lemmas: all these injections vanish at zero, as the class requires.

**Scope restriction (split frame bits):** the split gadgets' frame injections (`X̄` of the control
for the smooth split, `Z̄` of the target for the rough split) are not derived here: the library has
the split only as an exact code deformation of stabilizer groups (the `LatticeSurgery` split
statements), without a decoded-outcome identity. They remain part of the
definition of the class. See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset Matrix LatticeSurgery

namespace SurfaceComputation.SurgeryFrame

variable {n : ℕ}

/-! ### Injections of memory, preparation and readout -/

/-- **The frame injection of memory rounds on patch `q`** (DKLP §6.3): the residual class
`(δ₀, δ₁)` adds `X̄^{δ₀} Z̄^{δ₁}` at `q`. -/
def idleInject (q : Fin n) (δ : Fin 2 → F2) : Frame n := (Pi.single q (δ 0), Pi.single q (δ 1))

/-- **The frame injection of a `|0̄⟩` preparation on patch `q`** (DKLP §8.2): only the `X̄` part of
the residual class matters. -/
def prepZInject (q : Fin n) (δ : Fin 2 → F2) : Frame n := (Pi.single q (δ 0), 0)

/-- **The frame injection of a `|+̄⟩` preparation on patch `q`** (DKLP §8.2): only the `Z̄` part
matters. -/
def prepXInject (q : Fin n) (δ : Fin 2 → F2) : Frame n := (0, Pi.single q (δ 1))

/-- **The record flip of a readout by its decoder discrepancy** (DKLP §8.1): the decoded bit is
the true bit plus `δ₀`. -/
def readFlip (δ : Fin 1 → F2) : F2 := δ 0

/-- Memory injects nothing without discrepancy (DKLP §6.3). -/
theorem idleInject_zero (q : Fin n) : idleInject q 0 = 0 := by
  ext <;> simp [idleInject]

/-- A `|0̄⟩` preparation injects nothing without discrepancy (DKLP §8.2). -/
theorem prepZInject_zero (q : Fin n) : prepZInject q 0 = 0 := by
  ext <;> simp [prepZInject]

/-- A `|+̄⟩` preparation injects nothing without discrepancy (DKLP §8.2). -/
theorem prepXInject_zero (q : Fin n) : prepXInject q 0 = 0 := by
  ext <;> simp [prepXInject]

/-- A readout flips nothing without discrepancy (DKLP §8.1). -/
theorem readFlip_zero : readFlip 0 = 0 := rfl

/-! ### The logical action -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LogicalBlock ι)

/-- **The logical Pauli of a frame at patch `q`** (DKLP §6.3): `X̄^{x_q} Z̄^{z_q}`. -/
noncomputable def frameOp (e : Frame n) (q : Fin n) : Pauli ι :=
  B.logX ^ (e.1 q).val * B.logZ ^ (e.2 q).val

/-- **A residual that is a stabilizer times a logical Pauli acts on the code space as the logical
Pauli** (DKLP §3.1, §6.3: errors in the stabilizer are harmless). -/
theorem residual_mulVec {L S : Pauli ι} (hS : S ∈ B.code) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ B.code.codeSpace) : Pauli.toMatrix (L * S) *ᵥ ψ = Pauli.toMatrix L *ᵥ ψ := by
  rw [map_mul, ← Matrix.mulVec_mulVec, StabCode.mem_codeSpace.1 hψ S hS]

/-- **Memory in Pauli-frame form** (DKLP §6.3): if the residual of memory rounds on patch `q`
is `S` in the stabilizer times the logical Pauli of the injection `idleInject q δ`, the output on
any code state `ψ` is the ideal output `ψ` followed by that logical Pauli. -/
theorem idle_decoded (q : Fin n) (δ : Fin 2 → F2) {S : Pauli ι} (hS : S ∈ B.code)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ B.code.codeSpace) :
    Pauli.toMatrix (frameOp B (LogicalOp.idle.act 0 + idleInject q δ) q * S) *ᵥ ψ =
      Pauli.toMatrix (B.logX ^ (δ 0).val * B.logZ ^ (δ 1).val) *ᵥ ψ := by
  rw [residual_mulVec B hS hψ, LogicalOp.act_zero, zero_add]
  simp [frameOp, idleInject]

/-- `X̄^x Z̄^z |c̄⟩ = (-1)^{z c} |c + x⟩` (DKLP §6.3). -/
theorem logXZ_mulVec_ket (x z c : F2) :
    Pauli.toMatrix (B.logX ^ x.val * B.logZ ^ z.val) *ᵥ B.ket c =
      ((-1 : ℂ) ^ (z * c).val) • B.ket (c + x) := by
  rw [map_mul, ← Matrix.mulVec_mulVec, B.logZ_pow_mulVec_ket, Matrix.mulVec_smul,
    B.logX_pow_mulVec_ket]

/-- `X̄^x |+̄_a⟩ = (-1)^{x a} |+̄_a⟩` (DKLP §8.2). -/
theorem logX_pow_mulVec_ketX (x a : F2) :
    Pauli.toMatrix (B.logX ^ x.val) *ᵥ B.ketX a = ((-1 : ℂ) ^ (x * a).val) • B.ketX a := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp
  · simpa [show (1 : F2).val = 1 from rfl] using B.logX_mulVec_ketX a

/-- `Z̄^z |+̄_a⟩ = |+̄_{a + z}⟩` (DKLP §8.2). -/
theorem logZ_pow_mulVec_ketX (z a : F2) :
    Pauli.toMatrix (B.logZ ^ z.val) *ᵥ B.ketX a = B.ketX (a + z) := by
  rcases F2.eq_zero_or_eq_one z with rfl | rfl
  · simp
  · simpa [show (1 : F2).val = 1 from rfl] using B.logZ_mulVec_ketX a

/-- `X̄^x Z̄^z |+̄_c⟩ = (-1)^{x (c + z)} |+̄_{c + z}⟩` (DKLP §8.2). -/
theorem logXZ_mulVec_ketX (x z c : F2) :
    Pauli.toMatrix (B.logX ^ x.val * B.logZ ^ z.val) *ᵥ B.ketX c =
      ((-1 : ℂ) ^ (x * (c + z)).val) • B.ketX (c + z) := by
  rw [map_mul, ← Matrix.mulVec_mulVec, logZ_pow_mulVec_ketX, logX_pow_mulVec_ketX]

/-- **Preparation of `|0̄⟩` in Pauli-frame form** (DKLP §8.2): with residual `S` in the stabilizer
times `X̄^{δ₀} Z̄^{δ₁}`, the prepared state is the ideal `|0̄⟩` followed by the logical Pauli of the
injection `prepZInject q δ` (the frame of `q` erased by the preparation, then `X̄^{δ₀}`). -/
theorem prepZ_decoded (q : Fin n) (δ : Fin 2 → F2) {S : Pauli ι} (hS : S ∈ B.code) :
    Pauli.toMatrix (B.logX ^ (δ 0).val * B.logZ ^ (δ 1).val * S) *ᵥ B.ket 0 =
      Pauli.toMatrix (frameOp B ((LogicalOp.prepZ q).act 0 + prepZInject q δ) q) *ᵥ B.ket 0 := by
  have hf : frameOp B (prepZInject q δ) q = B.logX ^ (δ 0).val * B.logZ ^ (0 : F2).val := by
    simp [frameOp, prepZInject]
  rw [residual_mulVec B hS (B.ket_mem_codeSpace 0), LogicalOp.act_zero, zero_add, hf,
    logXZ_mulVec_ket, logXZ_mulVec_ket]
  simp

/-- **Preparation of `|+̄⟩` in Pauli-frame form** (DKLP §8.2): with residual `S` in the
stabilizer times `X̄^{δ₀} Z̄^{δ₁}`, the prepared state is, up to the sign `(-1)^{δ₀ δ₁}`, the
ideal `|+̄⟩` followed by the logical Pauli of the injection `prepXInject q δ` (`Z̄^{δ₁}`). -/
theorem prepX_decoded (q : Fin n) (δ : Fin 2 → F2) {S : Pauli ι} (hS : S ∈ B.code) :
    Pauli.toMatrix (B.logX ^ (δ 0).val * B.logZ ^ (δ 1).val * S) *ᵥ B.ketPlus =
      ((-1 : ℂ) ^ (δ 0 * δ 1).val) •
        (Pauli.toMatrix (frameOp B ((LogicalOp.prepX q).act 0 + prepXInject q δ) q) *ᵥ
          B.ketPlus) := by
  have hf : frameOp B (prepXInject q δ) q = B.logX ^ (0 : F2).val * B.logZ ^ (δ 1).val := by
    simp [frameOp, prepXInject]
  rw [residual_mulVec B hS B.ketPlus_mem_codeSpace, LogicalOp.act_zero, zero_add, hf,
    LogicalBlock.ketPlus, logXZ_mulVec_ketX, logXZ_mulVec_ketX]
  simp

/-- **Measurement of a Pauli on an eigenvector** (DKLP §8.1): if `P v = (-1)^a v`, the projection
onto the outcome `m` keeps `v` when `a = m` and kills it otherwise. -/
theorem measProj_mulVec_of_eigen {P : Pauli ι} {v : (ι → F2) → ℂ} {a : F2}
    (hv : Pauli.toMatrix P *ᵥ v = ((-1 : ℂ) ^ a.val) • v) (m : F2) :
    Pauli.measProj P m *ᵥ v = if a = m then v else 0 := by
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [Pauli.signed_zero, hv]
    simp only [show (0 : F2).val = 0 from rfl, pow_zero, one_smul, ↓reduceIte, ← two_smul ℂ v,
      smul_smul]
    norm_num
  · rw [Pauli.signed_zero, hv]
    simp [show (1 : F2).val = 1 from rfl, show (1 : F2) ≠ 0 by decide]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, hv]
    simp [show (0 : F2) ≠ 1 by decide]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, hv]
    simp only [show (1 : F2).val = 1 from rfl, pow_one, neg_one_smul, neg_neg, ↓reduceIte,
      ← two_smul ℂ v, smul_smul]
    norm_num

/-- **`Z̄` readout in Pauli-frame form** (DKLP §8.1): on the state `|c̄⟩` carrying the frame
`(x, z)` at the patch, the outcome `m` occurs only for `m = c + LogicalOp.record (readZ q) e`,
i.e. the ideal outcome `c` flipped by the frame's `X̄` part. -/
theorem readZ_decoded (e : Frame n) (q : Fin n) (c m : F2) :
    Pauli.measProj B.logZ m *ᵥ (Pauli.toMatrix (frameOp B e q) *ᵥ B.ket c) =
      if c + (LogicalOp.readZ q).record e = m then Pauli.toMatrix (frameOp B e q) *ᵥ B.ket c
      else 0 := by
  have hv : Pauli.toMatrix B.logZ *ᵥ (Pauli.toMatrix (frameOp B e q) *ᵥ B.ket c) =
      ((-1 : ℂ) ^ (c + e.1 q).val) • (Pauli.toMatrix (frameOp B e q) *ᵥ B.ket c) := by
    rw [frameOp, logXZ_mulVec_ket, Matrix.mulVec_smul, B.logZ_mulVec_ket, smul_comm]
  exact measProj_mulVec_of_eigen hv m

/-- **`X̄` readout in Pauli-frame form** (DKLP §8.1): on the state `|+̄_c⟩` carrying the frame
`(x, z)` at the patch, the outcome `m` occurs only for `m = c + LogicalOp.record (readX q) e`,
the ideal outcome flipped by the frame's `Z̄` part. -/
theorem readX_decoded (e : Frame n) (q : Fin n) (c m : F2) :
    Pauli.measProj B.logX m *ᵥ (Pauli.toMatrix (frameOp B e q) *ᵥ B.ketX c) =
      if c + (LogicalOp.readX q).record e = m then Pauli.toMatrix (frameOp B e q) *ᵥ B.ketX c
      else 0 := by
  have hv : Pauli.toMatrix B.logX *ᵥ (Pauli.toMatrix (frameOp B e q) *ᵥ B.ketX c) =
      ((-1 : ℂ) ^ (c + e.2 q).val) • (Pauli.toMatrix (frameOp B e q) *ᵥ B.ketX c) := by
    rw [frameOp, logXZ_mulVec_ketX, Matrix.mulVec_smul, B.logX_mulVec_ketX, smul_comm]
  exact measProj_mulVec_of_eigen hv m

/-- **A decoded readout record** (DKLP §8.1): the announced bit is the true outcome plus the
decoder discrepancy, so the record differs from the ideal outcome `c` by
`LogicalOp.record (readZ q) e + readFlip δ`, the record flip of `Circuit.recordFlip`. -/
theorem readZ_record (e : Frame n) (q : Fin n) (c : F2) (δ : Fin 1 → F2) :
    (c + (LogicalOp.readZ q).record e) + δ 0 =
      c + ((LogicalOp.readZ q).record e + readFlip δ) := by
  rw [readFlip, add_assoc]

end SurfaceComputation.SurgeryFrame
