/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertKnillCircuit

/-!
# Steane and Knill measurement as Hilbert-space circuits

This file builds Steane measurement (Gottesman, Section 12.3.2, Figure 12.10) and Knill
measurement (Section 12.4.2, Figure 12.14) as concrete Hilbert-space circuits with locations,
proves that their Pauli branches realize the frame-model gadgets `PauliFrame.steaneMeas` and
`PauliFrame.knillMeas` of `FTQCLean.FT.FTMeasurement`, and obtains the measurement halves of
Theorems 12.5 and 12.6 in Hilbert space under arbitrary CP faults at every location (including the
ancilla preparation). It also defines the Hilbert-space non-destructive MCP and MPP (eqs. (12.30)
and (12.31)), which were only stated in the Pauli-frame model.

## The model

* **Register.** A data block and an ancilla block, `ι ⊕ ι` (data `inl`). A gadget is a
  `LocGadget (ι ⊕ ι) Loc (Matrix X (ι → F2) ℂ)` (`MeasCircuit.measCircuit`): its value for given
  fault operators is the Kraus operator for one record of the final transversal measurements. The
  ancilla comes from a preparation circuit `P0 : LocGadget ι L _` whose fault operators are
  restricted to the ancilla block; the hypothesis is that its Pauli branches realize a frame
  preparation gadget (`PauliFrame.RealizesPrep`), met by `ECCircuit.idealPrep` for
  `PrepGadget.idealWithError`.
* **Gates and measurements.** The transversal `CNOT` is a basis permutation
  (`MeasCircuit.permMat`); the `Z` measurement of the ancilla with record `m` is
  `(I ⊗ ⟨m|)` (`MeasCircuit.measZ`), the `X` measurement of a block the functional
  `⟨m| H^{⊗n}` (`MeasCircuit.rowX`). Every gate and measurement is a location whose fault
  operator, arbitrary on its qubits, follows it (precedes it for a measurement).
* **Non-destructive measurement in Hilbert space.** A Kraus branch `K` with `s` faults reporting
  an outcome whose ideal projector is `Pm` satisfies the *non-destructive MCP*
  (`Gadget.IsNDMCPH`, eq. (12.30)) when for `r + s ≤ t` the ideal decoder after `K` on the
  `r`-filter space is a combination of the ideal logical projector `E† Pm E` after the ideal decoder
  (`Gadget.IdealDecodeCorrect` with the logical projector `Gadget.logicalOp`), and the *MPP*
  (`Gadget.IsMPPH`, eq. (12.31)) when it maps the `r`-filter space into the `(r + s)`-filter
  space. Together they say that `K` is a gate gadget implementing the logical projector
  (`Gadget.isGa_of_isNDMCPH`). The frame realization is `PauliFrame.RealizesNDMeas`.
* **Knill measurement of a general logical Pauli.** The transversal Bell measurement of data
  `χ` and ancilla `α` with record `(mx | mz)` has amplitude `2^{-n/2} α ⬝ (X^{mx} Z^{mz} χ)`
  (`MeasCircuit.knillMeas_ideal`), a *bilinear* pairing. So the ancilla must be fixed by the
  *transposes* of the stabilizers and of the measured Hermitian Pauli `g`
  (`MeasCircuit.bell_amplitude`): for real stabilizers and a real `g` (CSS codes, `|0̄⟩`, logical
  `Z`, `MeasCircuit.transpose_toMatrix_mulVec_zeroState`) this is the book's condition, while for
  a Pauli with an odd number of `Y`s the transpose differs by a sign (`(i^k X^x Z^z)ᵀ =
  (-1)^{x·z} i^k X^x Z^z`, `MeasCircuit.transpose_toMatrix`).

## Main statements

* `PauliFrame.RealizesNDMeas.isNDMCPH`, `PauliFrame.RealizesNDMeas.isMPPH`: frame non-destructive
  MCP and MPP give the Hilbert ones.
* `PauliFrame.MeasCircuit.steaneMeasCircuit_realizesNDMeas`: the Pauli branches of the Steane
  measurement circuit realize `PauliFrame.steaneMeas`.
* `PauliFrame.MeasCircuit.steaneMeasCircuit_hilbert` (**Theorem 12.5, Steane measurement, in
  Hilbert space**, arbitrary CP faults) and
  `PauliFrame.MeasCircuit.exists_steaneMeasCircuit_hilbert` (unconditional: every CSS code of
  distance `2 t + 1`, ideal `|0̄⟩` with faults).
* `PauliFrame.MeasCircuit.knillMeasCircuit_realizesMeas`: the Pauli branches of the Knill
  measurement circuit realize `PauliFrame.knillMeas`.
* `PauliFrame.MeasCircuit.knillMeasCircuit_hilbert_isMCPH` (**Theorem 12.6, Knill measurement, in
  Hilbert space**, arbitrary CP faults, any stabilizer code),
  `PauliFrame.MeasCircuit.knillMeasCircuit_ideal_hilbert_isMCPH` (ideal ancilla preparation with
  faults) and `PauliFrame.MeasCircuit.knillMeasCircuit_zeroState_hilbert_isMCPH` (every CSS code,
  every logical `Z`, the ancilla `|0̄⟩`).

**Book remark.** Section 12.4.2 reads the outcome of `P ⊗ P` from the transversal Bell record for
an arbitrary stabilizer code. In Hilbert space the Bell record pairs the data with the *transpose*
of the ancilla's stabilizer, so the classical decoding is the book's only when the ancilla is fixed
by the transposes of the stabilizers and of `P` (for instance when the stabilizers and `P` have an
even number of `Y` factors, as for the five-qubit code with `Z̄ = Z^{⊗5}` and for CSS codes); for
a generator with an odd number of `Y`s the syndrome of the Bell record is offset by its `Y` parity.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Corollary 10.2, Definitions 10.10–10.18, Section 12.3.2 (eqs. (12.30), (12.31),
Figure 12.10), Theorem 12.5, Section 12.4.2 (Figure 12.14), Theorem 12.6.
-/

open Finset Matrix

/-! ### Non-destructive measurement in Hilbert space: eqs. (12.30) and (12.31) -/

namespace Gadget

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- The logical operator of a physical operator `Pm` that preserves the code space: `Pm` read in
the logical coordinates of the encoder, `E† Pm E`. For the projector of an ideal measurement onto
one outcome it is the projector of the ideal logical measurement onto that outcome. -/
noncomputable def logicalOp {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (Pm : Matrix (ι → F2) (ι → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ :=
  (F.encoderMatrix z)ᴴ * Pm * F.encoderMatrix z

/-- An operator preserving the code space acts on encoded states as its logical operator:
`Pm E v = E (E† Pm E v)`. -/
theorem mulVec_encoderMatrix_eq {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) {Pm : Matrix (ι → F2) (ι → F2) ℂ}
    (hPm : ∀ χ ∈ S.codeSpace, Pm *ᵥ χ ∈ S.codeSpace) (v : (lam → F2) → ℂ) :
    Pm *ᵥ (F.encoderMatrix z *ᵥ v) = F.encoderMatrix z *ᵥ (logicalOp F z Pm *ᵥ v) := by
  have hχ := hPm _ (PauliFrame.encoderMatrix_mulVec_mem_codeSpace F z v)
  rw [← F.range_encoderMatrix z] at hχ
  obtain ⟨w, hw⟩ := hχ
  change F.encoderMatrix z *ᵥ w = _ at hw
  rw [← hw, logicalOp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw,
    Matrix.mulVec_mulVec (M := (F.encoderMatrix z)ᴴ), F.conjTranspose_encoderMatrix_mul_self z,
    Matrix.one_mulVec]

/-- **The non-destructive MCP in Hilbert space** (Gottesman, eq. (12.30)): a Kraus branch `K` of a
non-destructive measurement reporting an outcome whose ideal projector is `Pm`, with `s` faults,
acts on every `r`-filtered input with `r + s ≤ t` as the ideal logical measurement under the
ideal decoder: every syndrome branch of the ideal decoder after `K` is a combination of the ideal
logical projector `E† Pm E` after the ideal decoder. -/
def IsNDMCPH [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (t : ℕ) (Pm K : Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) :
    Prop :=
  ∀ r, r + s ≤ t → IdealDecodeCorrect F z r (logicalOp F z Pm) K

/-- **The measurement propagation property in Hilbert space** (MPP, Gottesman, eq. (12.31)): a
Kraus branch with `s` faults maps the `r`-filter space into the `(r + s)`-filter space when
`r + s ≤ t`. -/
def IsMPPH (S : StabCode ι) (t : ℕ) (K : Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) : Prop :=
  ∀ r, r + s ≤ t → MapsErrorSpace S r (r + s) K

/-- A Kraus branch with the non-destructive MCP and the MPP is a gate gadget (Definition 10.10)
implementing the ideal logical projector. -/
theorem isGa_of_isNDMCPH [Fintype κ] [DecidableEq κ] {S : StabCode ι} {F : S.Frame lam κ}
    {z : F.toLogicalFrame.ZeroState} {t s : ℕ} {Pm K : Matrix (ι → F2) (ι → F2) ℂ}
    (h₁ : IsNDMCPH F z t Pm K s) (h₂ : IsMPPH S t K s) : IsGa F z t (logicalOp F z Pm) K s :=
  ⟨h₂, h₁⟩

/-- The Kraus branches with the non-destructive MCP, a subspace. -/
noncomputable def ndmcpSpace [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (t : ℕ) (Pm : Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) :
    Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ) :=
  ⨅ (r : ℕ) (_ : r + s ≤ t), correctSpace F z r (logicalOp F z Pm)

theorem mem_ndmcpSpace [Fintype κ] [DecidableEq κ] {S : StabCode ι} {F : S.Frame lam κ}
    {z : F.toLogicalFrame.ZeroState} {t s : ℕ} {Pm K : Matrix (ι → F2) (ι → F2) ℂ} :
    K ∈ ndmcpSpace F z t Pm s ↔ IsNDMCPH F z t Pm K s := by
  simp only [ndmcpSpace, Submodule.mem_iInf, mem_correctSpace]
  rfl

/-- The Kraus branches with the MPP, a subspace. -/
noncomputable def mppSpace (S : StabCode ι) (t s : ℕ) :
    Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ) :=
  ⨅ (r : ℕ) (_ : r + s ≤ t), passesSpace S r (r + s)

theorem mem_mppSpace {S : StabCode ι} {t s : ℕ} {K : Matrix (ι → F2) (ι → F2) ℂ} :
    K ∈ mppSpace S t s ↔ IsMPPH S t K s := by
  simp only [mppSpace, Submodule.mem_iInf]
  rfl

/-- **Filter propagation from the blocks.** For a correction table of least weight, an operator
maps the `r`-filter space into a subspace `V` as soon as it maps every block state
`dec t · codeword` with `wt (dec t) ≤ r` into `V`. -/
theorem forall_mem_errorSpace_of_blocks [Finite κ] {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {r : ℕ} {R : Type*}
    {V : Submodule ℂ (R → ℂ)} {op : Matrix R (ι → F2) ℂ}
    (h : ∀ t : κ → F2, (F.dec t).weight ≤ r → ∀ v : (lam → F2) → ℂ,
      op *ᵥ (Pauli.toMatrix (F.dec t) *ᵥ (F.encoderMatrix z *ᵥ v)) ∈ V)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.errorSpace r) : op *ᵥ ψ ∈ V := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [eq_sum_dec_mulVec F z ψ, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  by_cases ht : (F.dec t).weight ≤ r
  · exact h t ht _
  · rw [decodeKraus_mulVec_eq_zero_of_mem F z hMin hψ ht, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
    exact V.zero_mem

end Gadget

namespace PauliFrame

variable {ι lam κ Φ R O : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- Adding a stabilizer to a frame changes the frame state only by a phase, uniformly on the
code space. -/
theorem exists_frameState_add_mem_hat {S : StabCode ι} {s : Symp ι F2} (hs : s ∈ S.hat)
    (v : Symp ι F2) : ∃ c : ℂ, ∀ χ ∈ S.codeSpace, frameState (v + s) χ = c • frameState v χ := by
  obtain ⟨g, hg, rfl⟩ := StabCode.mem_hat.1 hs
  obtain ⟨a, ha⟩ := exists_eq_scalar_mul_of_toSymp_eq
    (P := GenPauli.ofSymp (v + g.toSymp)) (P' := GenPauli.ofSymp v * g)
    (by rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp])
  refine ⟨Complex.I ^ a.val, fun χ hχ => ?_⟩
  rw [frameState, frameState, ha, map_mul, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, StabCode.mem_codeSpace.1 hχ g hg]

/-- The operator of a sum of frames is a phase times the product of their operators. -/
theorem exists_toMatrix_ofSymp_add (u v : Symp ι F2) :
    ∃ c : ℂ, Pauli.toMatrix (GenPauli.ofSymp (u + v) : Pauli ι) =
      c • (Pauli.toMatrix (GenPauli.ofSymp u) * Pauli.toMatrix (GenPauli.ofSymp v)) := by
  obtain ⟨a, ha⟩ := exists_eq_scalar_mul_of_toSymp_eq
    (P := GenPauli.ofSymp (u + v)) (P' := GenPauli.ofSymp u * GenPauli.ofSymp v)
    (by rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp,
      GenPauli.toSymp_ofSymp])
  refine ⟨Complex.I ^ a.val, ?_⟩
  rw [ha, map_mul, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

/-- **A Kraus branch realizes a frame non-destructive measurement gadget with `s` faults.** For
every Pauli error `E` on the input there are a choice `ρ` of the randomness of the ideal
measurement and a frame branch `φ` with at most `s` faults such that, on every codeword `χ`, the
branch maps `E χ` to an amplitude (independent of `χ`) times the frame state `out ρ E φ` of the
projection `Pm (ideal ρ 0) χ` of `χ` onto the ideal outcome; when the amplitude is nonzero the
frame branch reports the outcome `o` of the Kraus branch. -/
def RealizesNDMeas (S : StabCode ι) (G : NDMeasGadget ι R Φ O) (ideal : R → Symp ι F2 → O)
    (Pm : O → Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) (o : O) (K : Matrix (ι → F2) (ι → F2) ℂ) :
    Prop :=
  ∀ E : Pauli ι, ∃ (ρ : R) (φ : Φ), G.faults φ ≤ s ∧ ∃ c : ℂ,
    (c ≠ 0 → G.outcome ρ E.toSymp φ = o) ∧ ∀ χ ∈ S.codeSpace,
      K *ᵥ (Pauli.toMatrix E *ᵥ χ) = c • frameState (G.out ρ E.toSymp φ) (Pm (ideal ρ 0) *ᵥ χ)

/-- **Frame non-destructive MCP gives the Hilbert non-destructive MCP.** Let `G` satisfy the
frame non-destructive MCP (eq. (12.30)) for the post-measurement stabilizer `W` on a code of
distance at least `2 t + 1`, let every projector `Pm o` preserve the code space, and let the
elements of `W` act as scalars on its range there. Then a Kraus branch realizing `G` with `s`
faults and outcome `o` satisfies the Hilbert non-destructive MCP for `Pm o`. -/
theorem RealizesNDMeas.isNDMCPH [Fintype κ] [DecidableEq κ] {S : StabCode ι}
    {G : NDMeasGadget ι R Φ O} {ideal : R → Symp ι F2 → O} {Pm : O → Matrix (ι → F2) (ι → F2) ℂ}
    {W : Submodule F2 (Symp ι F2)} {t s : ℕ} {o : O} {K : Matrix (ι → F2) (ι → F2) ℂ}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) (hG : G.IsNDMCP S.hat W t ideal)
    (hPm : ∀ o, ∀ χ ∈ S.codeSpace, Pm o *ᵥ χ ∈ S.codeSpace)
    (hW : ∀ o, ∀ w ∈ W, ∃ c : ℂ, ∀ χ ∈ S.codeSpace,
      Pauli.toMatrix (GenPauli.ofSymp w) *ᵥ (Pm o *ᵥ χ) = c • (Pm o *ᵥ χ))
    (h : RealizesNDMeas S G ideal Pm s o K) : Gadget.IsNDMCPH F z t (Pm o) K s := by
  intro r hrs
  have key : ∀ (t' s_out : κ → F2), ∃ b : ℂ, (F.dec t').weight ≤ r →
      F.decodeKraus z s_out * K * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
        b • Gadget.logicalOp F z (Pm o) := by
    intro t' s_out
    by_cases ht' : (F.dec t').weight ≤ r
    swap
    · exact ⟨0, fun h' => absurd h' ht'⟩
    obtain ⟨ρ, φ, hφ, c, hco, hK⟩ := h (F.dec t')
    by_cases hc : c = 0
    · refine ⟨0, fun _ => ?_⟩
      refine eq_of_forall_mulVec_eq fun v => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hK _ (encoderMatrix_mulVec_mem_codeSpace F z v), hc, zero_smul, Matrix.mulVec_zero,
        zero_smul, Matrix.zero_mulVec]
    have hout := hco hc
    obtain ⟨hid, l', hl', hdec⟩ := hG ρ r (F.dec t').toSymp 0 φ (Symp.dual S.hat).zero_mem
      (decodes_of_weight_le ht') (by omega)
    rw [hout] at hid
    rw [zero_add] at hl'
    obtain ⟨f, hf, hm⟩ := hdec
    -- the output frame is `f + l'` up to a stabilizer
    have hsplit : G.out ρ (F.dec t').toSymp φ =
        (f + l') + (G.out ρ (F.dec t').toSymp φ + f + l') := by
      f2_abel
    obtain ⟨c₁, hc₁⟩ := exists_frameState_add_mem_hat hm (f + l')
    obtain ⟨c₂, hc₂⟩ := exists_toMatrix_ofSymp_add f l'
    obtain ⟨c₃, hc₃⟩ := hW o l' hl'
    obtain ⟨c₄, hc₄⟩ := Gadget.exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd
      (Pauli.toMatrix_mem_siteErrors (P := (GenPauli.ofSymp f : Pauli ι))
        (by rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp]; omega)) s_out
    refine ⟨c * c₁ * c₂ * c₃ * c₄, fun _ => eq_of_forall_mulVec_eq fun v => ?_⟩
    have hχ := encoderMatrix_mulVec_mem_codeSpace F z v
    have hPχ := hPm o _ hχ
    have e1 : K *ᵥ (Pauli.toMatrix (F.dec t') *ᵥ (F.encoderMatrix z *ᵥ v)) =
        (c * c₁ * c₂ * c₃) • (Pauli.toMatrix (GenPauli.ofSymp f) *ᵥ
          (F.encoderMatrix z *ᵥ (Gadget.logicalOp F z (Pm o) *ᵥ v))) := by
      rw [hK _ hχ, ← hid, hsplit, hc₁ _ hPχ, frameState, hc₂, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, hc₃ _ hχ, Gadget.mulVec_encoderMatrix_eq F z (hPm o)]
      simp only [Matrix.mulVec_smul, smul_smul]
      congr 1
      ring
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc₄, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, Matrix.smul_mulVec]
  choose b hb using key
  exact Gadget.idealDecodeCorrect_of_blocks F z hMin (fun s_out t' => b t' s_out)
    fun t' ht' s_out => hb t' s_out ht'

omit [DecidableEq lam] in
/-- **Frame MPP gives the Hilbert MPP** (eq. (12.31)): a Kraus branch realizing a frame
non-destructive measurement gadget with the MPP maps the `r`-filter space into the
`(r + s)`-filter space when `r + s ≤ t`. -/
theorem RealizesNDMeas.isMPPH [Finite κ] {S : StabCode ι} {G : NDMeasGadget ι R Φ O}
    {ideal : R → Symp ι F2 → O} {Pm : O → Matrix (ι → F2) (ι → F2) ℂ} {t s : ℕ} {o : O}
    {K : Matrix (ι → F2) (ι → F2) ℂ} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hG : G.IsMPP S.hat t)
    (hPm : ∀ o, ∀ χ ∈ S.codeSpace, Pm o *ᵥ χ ∈ S.codeSpace)
    (h : RealizesNDMeas S G ideal Pm s o K) : Gadget.IsMPPH S t K s := by
  classical
  intro r hrs ψ hψ
  refine Gadget.forall_mem_errorSpace_of_blocks F z hMin (fun t' ht' v => ?_) hψ
  obtain ⟨ρ, φ, hφ, c, -, hK⟩ := h (F.dec t')
  have hχ := encoderMatrix_mulVec_mem_codeSpace F z v
  rw [hK _ hχ]
  refine Submodule.smul_mem _ c (S.errorSpace_mono (by omega : r + G.faults φ ≤ r + s) ?_)
  have hP := hG ρ r (F.dec t').toSymp φ (decodes_of_weight_le ht' |>.passesFilter
    S.hat_le_dual (Symp.dual S.hat).zero_mem) (by omega)
  rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) (G.out ρ (F.dec t').toSymp φ)] at hP
  exact passesFilter_toMatrix_mulVec_mem_errorSpace hP (hPm _ _ hχ)

end PauliFrame

/-! ### Circuit tools: basis permutations, two code blocks, layers of faults -/

namespace PauliFrame

namespace MeasCircuit

open ECCircuit

section Perm

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The matrix of a basis permutation, acting on states by `f ↦ f ∘ A`. -/
noncomputable def permMat (A : (Q → F2) → (Q → F2)) : Matrix (Q → F2) (Q → F2) ℂ :=
  LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ A)

theorem permMat_mulVec (A : (Q → F2) → (Q → F2)) (f : (Q → F2) → ℂ) :
    permMat A *ᵥ f = f ∘ A := by
  rw [permMat, LinearMap.toMatrix'_mulVec]
  rfl

/-- **Pushing a Pauli operator through a linear basis permutation** (a Clifford gate of `CNOT`
type): if `A` is an additive involution with adjoint `A'` for the dot product, the matrix of `A`
conjugates `X^x Z^z` to `X^{A x} Z^{A' z}`, with the same phase. -/
theorem permMat_mulVec_toMatrix {A A' : (Q → F2) → (Q → F2)}
    (hadd : ∀ s t, A (s + t) = A s + A t) (hinv : ∀ t, A (A t) = t)
    (hadj : ∀ z u, A' z ⬝ᵥ u = z ⬝ᵥ A u) (P : Pauli Q) (f : (Q → F2) → ℂ) :
    permMat A *ᵥ (Pauli.toMatrix P *ᵥ f) =
      Pauli.toMatrix ⟨A P.x, A' P.z, P.phase⟩ *ᵥ (permMat A *ᵥ f) := by
  funext s
  rw [permMat_mulVec, permMat_mulVec, Function.comp_apply, toMatrix_mulVec_apply,
    toMatrix_mulVec_apply, Function.comp_apply]
  have h1 : A (s + A P.x) = A s + P.x := by rw [hadd, hinv]
  simp only
  rw [h1, hadj, h1]

end Perm

section Layers

variable {L Q : Type*} [Fintype L] [Fintype Q] [DecidableEq Q]

/-- A layer of fault locations after the matrix `F` on the register `Q`: `N ↦ (∏ₗ N l) F`. -/
noncomputable def layerQ (F : Matrix (Q → F2) (Q → F2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : L => Matrix (Q → F2) (Q → F2) ℂ)
      (Matrix (Q → F2) (Q → F2) ℂ) :=
  (LinearMap.mulRight ℂ F).compMultilinearMap (prodML L _)

theorem layerQ_pauli (F : Matrix (Q → F2) (Q → F2) ℂ) (P : L → Pauli Q) :
    layerQ F (fun l => Pauli.toMatrix (P l)) = Pauli.toMatrix (lprod P) * F := by
  rw [layerQ, LinearMap.compMultilinearMap_apply, prodML_toMatrix_lprod]
  rfl

/-- Sequential composition `(A, B) ↦ B A` on the register `Q`. -/
noncomputable def seqBilQ :
    Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ] Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ]
      Matrix (Q → F2) (Q → F2) ℂ :=
  (LinearMap.mul ℂ _).flip

omit [DecidableEq Q] in
/-- A layer of Pauli faults vanishes on every qubit outside the supports of its faulty
locations. -/
theorem lprod_eq_zero_of {P : L → Pauli Q} {Φ : Finset L} {supp : L → Finset Q}
    (h1 : ∀ l ∈ Φ, (P l).support ⊆ supp l) (h2 : ∀ l ∉ Φ, P l = 1) {q : Q}
    (hq : ∀ l ∈ Φ, q ∉ supp l) : (lprod P).x q = 0 ∧ (lprod P).z q = 0 := by
  by_contra hne
  have hmem : q ∈ (lprod P).support := by
    rw [GenPauli.mem_support]
    tauto
  obtain ⟨l, hl, hql⟩ := mem_support_lprod h1 h2 hmem
  exact hq l hl hql

/-- The Pauli operator `P` read on the sites `e i`, as a symplectic vector. -/
def siteSymp {ι : Type*} (e : ι → Q) (P : Pauli Q) : Symp ι F2 :=
  Symp.mk (fun i => P.x (e i)) (fun i => P.z (e i))

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
@[simp] theorem x_siteSymp {ι : Type*} (e : ι → Q) (P : Pauli Q) (i : ι) :
    Symp.x (siteSymp e P) i = P.x (e i) := rfl

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
@[simp] theorem z_siteSymp {ι : Type*} (e : ι → Q) (P : Pauli Q) (i : ι) :
    Symp.z (siteSymp e P) i = P.z (e i) := rfl

omit [DecidableEq Q] in
/-- **The faults of a transversal layer are supported on its faulty locations.** If the location
`i` of a layer acts on qubits meeting the image of `e` only at `e i`, the part of the layer on the
sites `e` is supported on the fault path. -/
theorem support_siteSymp_lprod_subset {ι : Type*} [Fintype ι] {P : ι → Pauli Q}
    {Φ : Finset ι} {supp : ι → Finset Q} (h1 : ∀ i ∈ Φ, (P i).support ⊆ supp i)
    (h2 : ∀ i ∉ Φ, P i = 1) {e : ι → Q} (he : ∀ i, ∀ q ∈ supp i, ∀ j, q = e j → j = i) :
    Symp.support (siteSymp e (lprod P)) ⊆ Φ := by
  intro j hj
  by_contra hjΦ
  have h0 := lprod_eq_zero_of h1 h2 (q := e j) fun l hl hql => hjΦ (he l _ hql j rfl ▸ hl)
  simp [Symp.mem_support, siteSymp, h0.1, h0.2] at hj

end Layers

section Pair

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The `Z`-basis measurement of the ancilla block with the record `m`, keeping the data block:
`Ψ ↦ (I ⊗ ⟨m|) Ψ`. -/
noncomputable def measZ (m : κ → F2) : Matrix (ι → F2) (ι ⊕ κ → F2) ℂ :=
  Matrix.of fun d t => if t = Sum.elim d m then 1 else 0

theorem measZ_mulVec (m : κ → F2) (Ψ : (ι ⊕ κ → F2) → ℂ) (d : ι → F2) :
    (measZ m *ᵥ Ψ) d = Ψ (Sum.elim d m) := by
  simp [measZ, Matrix.mulVec, dotProduct]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem elim_add (d : ι → F2) (m : κ → F2) (x : ι ⊕ κ → F2) :
    Sum.elim d m + x = Sum.elim (d + fun i => x (Sum.inl i)) (m + fun i => x (Sum.inr i)) := by
  funext q
  rcases q with i | i <;> rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem dotProduct_elim (z : ι ⊕ κ → F2) (d : ι → F2) (m : κ → F2) :
    z ⬝ᵥ Sum.elim d m = (fun i => z (Sum.inl i)) ⬝ᵥ d + (fun i => z (Sum.inr i)) ⬝ᵥ m := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- **A Pauli operator before the `Z` measurement of the ancilla** shifts the record by its `X`
part there, multiplies by a sign independent of the state and acts on the data by its part
there (without phase). -/
theorem measZ_mulVec_toMatrix (m : κ → F2) (P : Pauli (ι ⊕ κ)) (Ψ : (ι ⊕ κ → F2) → ℂ) :
    measZ m *ᵥ (Pauli.toMatrix P *ᵥ Ψ) =
      (Pauli.phaseChar P.phase * sgn ((fun i => P.z (Sum.inr i)) ⬝ᵥ
          (m + fun i => P.x (Sum.inr i)))) •
        (Pauli.toMatrix (pullP0 Sum.inl P) *ᵥ (measZ (m + fun i => P.x (Sum.inr i)) *ᵥ Ψ)) := by
  funext d
  rw [measZ_mulVec, toMatrix_mulVec_apply, Pi.smul_apply, toMatrix_mulVec_apply, measZ_mulVec,
    smul_eq_mul, elim_add, dotProduct_elim, sgn_add]
  simp only [pullP0_phase, pullP0_x, pullP0_z, AddChar.map_zero_eq_one, one_mul,
    Function.comp_def]
  ring

/-- The input of a gadget on two blocks: the matrix of `ψ ↦ ψ ⊗ Γ` (data on `inl`, ancilla
state `Γ` on `inr`), linear in `Γ`. -/
noncomputable def embed2 : ((κ → F2) → ℂ) →ₗ[ℂ] Matrix (ι ⊕ κ → F2) (ι → F2) ℂ where
  toFun Γ := Matrix.of fun t d =>
    if (fun i => t (Sum.inl i)) = d then Γ (fun i => t (Sum.inr i)) else 0
  map_add' Γ Γ' := by
    ext t d
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c Γ := by
    ext t d
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

omit [Fintype κ] [DecidableEq κ] in
theorem embed2_mulVec (Γ : (κ → F2) → ℂ) (ψ : (ι → F2) → ℂ) :
    embed2 Γ *ᵥ ψ = tensor (Equiv.refl (ι ⊕ κ)) ψ Γ := by
  funext t
  simp only [Matrix.mulVec, dotProduct, embed2, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tensor,
    Equiv.refl_apply]
  ring

end Pair

section TwoBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The basis map of the transversal `CNOT` from the data block `inl` (controls) to the ancilla
block `inr` (targets). -/
def cnot2 (t : ι ⊕ ι → F2) : ι ⊕ ι → F2 :=
  fun q => t q + Sum.elim (fun _ => 0) (fun i => t (Sum.inl i)) q

/-- The map of `Z` parts under the transversal `CNOT`: `Z` propagates from the targets back to the
controls. -/
def cnot2Adj (z : ι ⊕ ι → F2) : ι ⊕ ι → F2 :=
  fun q => z q + Sum.elim (fun i => z (Sum.inr i)) (fun _ => 0) q

omit [Fintype ι] [DecidableEq ι] in
theorem cnot2_add (s t : ι ⊕ ι → F2) : cnot2 (s + t) = cnot2 s + cnot2 t := by
  funext q
  rcases q with i | i <;> simp only [cnot2, Pi.add_apply, Sum.elim_inl, Sum.elim_inr] <;> ring

omit [Fintype ι] [DecidableEq ι] in
theorem cnot2_cnot2 (t : ι ⊕ ι → F2) : cnot2 (cnot2 t) = t := by
  funext q
  rcases q with i | i
  · simp [cnot2]
  · simp only [cnot2, Sum.elim_inr, Sum.elim_inl, add_zero]
    rw [add_assoc, f2_add_self, add_zero]

omit [DecidableEq ι] in
theorem cnot2Adj_dotProduct (z u : ι ⊕ ι → F2) : cnot2Adj z ⬝ᵥ u = z ⬝ᵥ cnot2 u := by
  simp only [dotProduct, Fintype.sum_sum_type, cnot2, cnot2Adj, Sum.elim_inl, Sum.elim_inr,
    add_mul, mul_add, Finset.sum_add_distrib, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero]
  ring

/-- The matrix of the transversal `CNOT` from the data block to the ancilla block. -/
noncomputable def cnotMat2 : Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ := permMat cnot2

/-- The conjugate of a Pauli operator by the transversal `CNOT` (Gottesman, Table 6.1). -/
def cnot2Conj (P : Pauli (ι ⊕ ι)) : Pauli (ι ⊕ ι) := ⟨cnot2 P.x, cnot2Adj P.z, P.phase⟩

theorem cnotMat2_mulVec_toMatrix (P : Pauli (ι ⊕ ι)) (f : (ι ⊕ ι → F2) → ℂ) :
    cnotMat2 *ᵥ (Pauli.toMatrix P *ᵥ f) =
      Pauli.toMatrix (cnot2Conj P) *ᵥ (cnotMat2 *ᵥ f) :=
  permMat_mulVec_toMatrix cnot2_add cnot2_cnot2 cnot2Adj_dotProduct P f

/-- The `X`-basis measurement of a block with the record `m`, as a linear functional:
`ψ ↦ ⟨m| H^{⊗n} ψ`. -/
noncomputable def rowX (m : ι → F2) : Matrix Unit (ι → F2) ℂ :=
  Matrix.of fun _ a => hadRow m a

theorem rowX_mulVec (m : ι → F2) (ψ : (ι → F2) → ℂ) (u : Unit) :
    (rowX m *ᵥ ψ) u = ∑ a, hadRow m a * ψ a := rfl

/-- **A Pauli operator before an `X`-basis measurement** shifts the record by its `Z` part and
multiplies by a sign independent of the state. -/
theorem rowX_mulVec_toMatrix (m : ι → F2) (P : Pauli ι) (ψ : (ι → F2) → ℂ) :
    rowX m *ᵥ (Pauli.toMatrix P *ᵥ ψ) =
      (Pauli.phaseChar P.phase * sgn (m ⬝ᵥ P.x)) • (rowX (m + P.z) *ᵥ ψ) := by
  funext u
  rw [rowX_mulVec, Pi.smul_apply, rowX_mulVec, smul_eq_mul, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight P.x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.coe_addRight, toMatrix_mulVec_apply, add_assoc, f2_add_self, add_zero,
    hadRow_add_right, hadRow_add_left]
  ring

/-- The bilinear map `(Γ, M) ↦ K M (· ⊗ Γ)` of a gadget on two blocks with final measurement
Kraus operator `K`. -/
noncomputable def circBil2 {X : Type*} (K : Matrix X (ι ⊕ ι → F2) ℂ) :
    ((ι → F2) → ℂ) →ₗ[ℂ] Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ →ₗ[ℂ] Matrix X (ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (fun Γ M => K * M * embed2 Γ)
    (fun Γ Γ' M => by rw [map_add, Matrix.mul_add])
    (fun c Γ M => by rw [map_smul, Matrix.mul_smul])
    (fun Γ M M' => by rw [Matrix.mul_add, Matrix.add_mul])
    (fun c Γ M => by rw [Matrix.mul_smul, Matrix.smul_mul])

/-- **A measurement gadget on a data block and an ancilla block**, as a circuit with locations:
the ancilla preparation (locations `La`, output `anc N`), the rest of the circuit (locations `Lb`,
operator `body N` on the two blocks) and the Kraus operator `K` of the final measurements. -/
noncomputable def measCircuit {X La Lb : Type*} (supp : La ⊕ Lb → Finset (ι ⊕ ι))
    (anc : MultilinearMap (RingHom.id ℂ) (fun _ : La => Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ)
      ((ι → F2) → ℂ))
    (body : MultilinearMap (RingHom.id ℂ) (fun _ : Lb => Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ)
      (Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ))
    (K : Matrix X (ι ⊕ ι → F2) ℂ) : LocGadget (ι ⊕ ι) (La ⊕ Lb) (Matrix X (ι → F2) ℂ) where
  supp := supp
  eval := mlSumElim (circBil2 K) anc body

theorem measCircuit_pauliBranch {X La Lb : Type*} (supp : La ⊕ Lb → Finset (ι ⊕ ι))
    (anc : MultilinearMap (RingHom.id ℂ) (fun _ : La => Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ)
      ((ι → F2) → ℂ))
    (body : MultilinearMap (RingHom.id ℂ) (fun _ : Lb => Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ)
      (Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ))
    (K : Matrix X (ι ⊕ ι → F2) ℂ) (Pf : La ⊕ Lb → Pauli (ι ⊕ ι)) :
    (measCircuit supp anc body K).pauliBranch Pf =
      K * body (fun l => Pauli.toMatrix (Pf (Sum.inr l))) *
        embed2 (anc fun l => Pauli.toMatrix (Pf (Sum.inl l))) :=
  rfl

/-- The ancilla preparation inside a two-block gadget: the preparation circuit `P0` on the
ancilla block, its fault operators restricted to that block. -/
noncomputable def ancPrep {L0 : Type*} (P0 : LocGadget ι L0 ((ι → F2) → ℂ)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : L0 => Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ)
      ((ι → F2) → ℂ) :=
  P0.eval.compLinearMap fun _ => restrictLin (Sum.inr : ι → ι ⊕ ι)

/-- **The ancilla preparation of a Pauli branch.** If the preparation circuit realizes a frame
preparation gadget, a Pauli branch of the big circuit whose faults at the preparation locations
of `Ψ` act on the ancilla block gives a multiple of a frame state of the ideal ancilla. -/
theorem ancPrep_pauli {L0 Φ0 : Type*} {P0 : LocGadget ι L0 ((ι → F2) → ℂ)}
    {A : PrepGadget ι Φ0} {α : (ι → F2) → ℂ}
    (hP0 : ∀ (Ψ : Finset L0) (Pf : L0 → Pauli ι), P0.IsPauliFault Ψ Pf →
      RealizesPrep A Ψ.card α (P0.pauliBranch Pf))
    {Ψ : Finset L0} {Pf : L0 → Pauli (ι ⊕ ι)}
    (h1 : ∀ l ∈ Ψ, (Pf l).support ⊆ (P0.supp l).image Sum.inr) (h2 : ∀ l ∉ Ψ, Pf l = 1) :
    ∃ φ : Φ0, A.faults φ ≤ Ψ.card ∧ ∃ c : ℂ,
      ancPrep P0 (fun l => Pauli.toMatrix (Pf l)) = c • frameState (A.out φ) α := by
  have hinj : Function.Injective (Sum.inr : ι → ι ⊕ ι) := Sum.inr_injective
  have hr : ∀ P : Pauli (ι ⊕ ι), (∀ q ∉ Set.range (Sum.inr : ι → ι ⊕ ι), P.x q = 0 ∧ P.z q = 0) →
      restrictLin Sum.inr (Pauli.toMatrix P) = Pauli.toMatrix (pullP Sum.inr P) :=
    fun P hP => restrictLin_toMatrix hinj hP
  have hPF : P0.IsPauliFault Ψ (fun l => pullP Sum.inr (Pf l)) := by
    refine ⟨fun l hl j hj => ?_, fun l hl => ?_⟩
    · have hq : Sum.inr j ∈ (Pf l).support := by simpa [GenPauli.mem_support] using hj
      obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 (h1 l hl hq)
      rw [Sum.inr_injective hjj] at hj'
      exact hj'
    · change pullP _ (Pf l) = 1
      rw [h2 l hl]
      rfl
  obtain ⟨φ, hφ, c, hc⟩ := hP0 _ _ hPF
  refine ⟨φ, hφ, c, ?_⟩
  rw [← hc]
  change P0.eval _ = P0.eval _
  congr 1
  funext l
  refine hr _ fun q hq => ?_
  by_cases hl : l ∈ Ψ
  · by_contra hne
    have hq' : q ∈ (Pf l).support := by
      rw [GenPauli.mem_support]
      tauto
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (h1 l hl hq')
    exact hq ⟨j, rfl⟩
  · rw [h2 l hl]
    exact ⟨rfl, rfl⟩

end TwoBlock

/-! ### Steane measurement as a circuit -/

section SteaneMeas

variable {ι L0 ρ : Type*} [Fintype ι] [DecidableEq ι]

/-- The locations of the Steane measurement circuit: those of the `|0̄⟩` preparation, then one
location on each site for the transversal `CNOT` and one for the `Z` measurement of the
ancilla. -/
abbrev SteaneMeasLoc (ι L0 : Type*) := L0 ⊕ (ι ⊕ ι)

/-- The qubits of the locations of the Steane measurement circuit (data block `inl`, ancilla
block `inr`). -/
def steaneMeasSupp (P0 : LocGadget ι L0 ((ι → F2) → ℂ)) : SteaneMeasLoc ι L0 → Finset (ι ⊕ ι)
  | Sum.inl l => (P0.supp l).image Sum.inr
  | Sum.inr (Sum.inl i) => {Sum.inl i, Sum.inr i}
  | Sum.inr (Sum.inr i) => {Sum.inr i}

/-- The operator of the Steane measurement circuit between the ancilla preparation and the final
measurement: the transversal `CNOT` from the data to the ancilla and its faults, then the faults
of the ancilla measurement: `N ↦ M G U`. -/
noncomputable def steaneMeasBody :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι ⊕ ι => Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ)
      (Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ) :=
  mlSumElim seqBilQ (layerQ (L := ι) cnotMat2) (layerQ (L := ι) 1)

/-- **The Steane measurement circuit in Hilbert space** for the record `m` (Gottesman,
Section 12.3.2, Figure 12.10): the preparation circuit `P0` produces the ancilla `|0̄⟩`, a
transversal `CNOT` goes from the data block to the ancilla block, and the ancilla block is
measured transversally in the `Z` basis with the record `m`. The data block is kept. Every gate
and measurement is a location with an arbitrary fault operator (after the gate, before the
measurement). The value is the Kraus operator for the record `m`, from the data block to the
data block. -/
noncomputable def steaneMeasCircuit (P0 : LocGadget ι L0 ((ι → F2) → ℂ)) (m : ι → F2) :
    LocGadget (ι ⊕ ι) (SteaneMeasLoc ι L0) (Matrix (ι → F2) (ι → F2) ℂ) :=
  measCircuit (steaneMeasSupp P0) (ancPrep P0) steaneMeasBody (measZ m)

/-- The total Pauli operator of a Pauli branch of the Steane measurement circuit, pushed through
the transversal `CNOT` to the final measurement: the input error `E`, the ancilla frame `a` and
the layers of faults `G` (gate) and `M` (measurement). -/
def steaneMeasTotal (G M : Pauli (ι ⊕ ι)) (E : Pauli ι) (a : Symp ι F2) : Pauli (ι ⊕ ι) :=
  M * G * cnot2Conj (glueP (Equiv.refl (ι ⊕ ι)) E (GenPauli.ofSymp a))

/-- The ideal Steane measurement circuit: the record `m` keeps the amplitudes of the data on the
coset `m + C_X` (unnormalized `|0̄⟩`). -/
theorem steaneMeas_ideal (C : CSSCode ι) (m : ι → F2) (χ : (ι → F2) → ℂ) :
    measZ m *ᵥ (cnotMat2 *ᵥ tensor (Equiv.refl (ι ⊕ ι)) χ (zeroState C)) =
      fun d => χ d * zeroState C (d + m) := by
  funext d
  rw [measZ_mulVec, cnotMat2, permMat_mulVec, Function.comp_apply]
  simp only [tensor, Equiv.refl_apply, cnot2, Sum.elim_inl, Sum.elim_inr, add_zero]
  congr 2
  funext i
  exact add_comm _ _

/-- **The Steane measurement circuit on a Pauli branch, in Hilbert space.** -/
theorem steaneMeas_chain (C : CSSCode ι) (m : ι → F2) (G M : Pauli (ι ⊕ ι)) (E : Pauli ι)
    (a : Symp ι F2) (χ : (ι → F2) → ℂ) :
    measZ m *ᵥ (Pauli.toMatrix M *ᵥ (Pauli.toMatrix G *ᵥ (cnotMat2 *ᵥ
      tensor (Equiv.refl (ι ⊕ ι)) (Pauli.toMatrix E *ᵥ χ) (frameState a (zeroState C))))) =
      (Pauli.phaseChar (steaneMeasTotal G M E a).phase *
        sgn ((fun i => (steaneMeasTotal G M E a).z (Sum.inr i)) ⬝ᵥ
          (m + fun i => (steaneMeasTotal G M E a).x (Sum.inr i)))) •
        (Pauli.toMatrix (pullP0 Sum.inl (steaneMeasTotal G M E a)) *ᵥ
          fun d => χ d * zeroState C (d + (m + fun i => (steaneMeasTotal G M E a).x
            (Sum.inr i)))) := by
  rw [frameState, toMatrix_glueP_mulVec_tensor (Equiv.refl (ι ⊕ ι)) _
    (GenPauli.ofSymp_phase a), cnotMat2_mulVec_toMatrix, toMatrix_mulVec_toMatrix,
    toMatrix_mulVec_toMatrix, measZ_mulVec_toMatrix, steaneMeas_ideal]
  rfl

open Classical in
/-- **The Steane measurement of a codeword**: the coset of the record keeps the projection of the
codeword onto the logical `Z` outcome of the record when the record lies in `C_Z^⊥`, and nothing
otherwise. -/
theorem coset_zeroState_eq {C : CSSCode ι} {χ : (ι → F2) → ℂ}
    (hχ : χ ∈ C.toStabCode.codeSpace) (m : ι → F2) :
    (fun d => χ d * zeroState C (d + m)) =
      if m ∈ C.C_Z.dual then zParityProj C (zParities C m) *ᵥ χ else 0 := by
  classical
  funext d
  by_cases hd : d ∈ C.C_Z.dual
  swap
  · rw [Gadget.cssCode_codeSpace_support hχ hd, zero_mul]
    split_ifs
    · simp [zParityProj, Matrix.mulVec_diagonal, Gadget.cssCode_codeSpace_support hχ hd]
    · rfl
  split_ifs with hm
  · have key : d + m ∈ C.C_X ↔ zParities C d = zParities C m := by
      conv_lhs => rw [← LinearCode.dual_dual C.C_X]
      rw [LinearCode.mem_dual]
      constructor
      · intro h
        funext zb
        have h1 := h zb zb.property
        rw [dotProduct_add] at h1
        change (zb : ι → F2) ⬝ᵥ d = (zb : ι → F2) ⬝ᵥ m
        rw [← sub_eq_zero, f2_sub]
        exact h1
      · intro h zb hzb
        have h1 := congrFun h ⟨zb, hzb⟩
        change zb ⬝ᵥ d = zb ⬝ᵥ m at h1
        rw [dotProduct_add, h1, f2_add_self]
    rw [zParityProj, Matrix.mulVec_diagonal]
    simp only [zeroState, key]
    split_ifs <;> ring
  · have h : d + m ∉ C.C_X := by
      intro h
      apply hm
      have := C.C_Z.dual.add_mem (C.orth h) hd
      rwa [add_comm d m, add_assoc, f2_add_self, add_zero] at this
    simp [zeroState, h]

/-- The elements of the stabilizer of `|0̄⟩` act as signs on the projection of a codeword onto a
logical `Z` outcome: their `X` part is a stabilizer and their `Z` part a logical `Z` operator. -/
theorem toMatrix_ofSymp_zParityProj {C : CSSCode ι} {w : Symp ι F2} (hw : w ∈ zeroHat C)
    (ω : C.C_X.dual → F2) {χ : (ι → F2) → ℂ} (hχ : χ ∈ C.toStabCode.codeSpace) :
    Pauli.toMatrix (GenPauli.ofSymp w) *ᵥ (zParityProj C ω *ᵥ χ) =
      sgn (ω ⟨Symp.z w, hw.2⟩) • (zParityProj C ω *ᵥ χ) := by
  funext t
  have hx0 : ∀ zb : C.C_X.dual, (zb : ι → F2) ⬝ᵥ Symp.x w = 0 := fun zb => by
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 zb.property _ hw.1
  have hpar : zParities C (t + Symp.x w) = zParities C t := by
    funext zb
    rw [zParities, zParities, dotProduct_add, hx0, add_zero]
  have hpar' : zParities C (t + (GenPauli.ofSymp w : Pauli ι).x) = zParities C t := hpar
  have hχ' : χ (t + (GenPauli.ofSymp w : Pauli ι).x) = χ t := Gadget.cssCode_codeSpace_shift hχ _
    hw.1
  rw [toMatrix_mulVec_apply, Pi.smul_apply, zParityProj, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, hχ']
  by_cases h : zParities C t = ω
  · have hz : Symp.z w ⬝ᵥ (t + Symp.x w) = ω ⟨Symp.z w, hw.2⟩ := by
      rw [← h, dotProduct_add, hx0 ⟨Symp.z w, hw.2⟩, add_zero]
      rfl
    simp only [hpar, h, ↓reduceIte, GenPauli.ofSymp_phase, GenPauli.ofSymp_x,
      GenPauli.ofSymp_z, AddChar.map_zero_eq_one, one_mul, smul_eq_mul, hz]
  · simp only [hpar', h, ↓reduceIte, smul_eq_mul]
    ring

omit [DecidableEq ι] in
/-- The ideal outcome of the transversal `Z` measurement of a codeword with the ideal record
`x₀` is the logical parities of `x₀`. -/
theorem transversalZIdeal_zero (C : CSSCode ι) (x₀ : C.C_Z.dual) :
    transversalZIdeal C x₀ 0 = zParities C x₀ := by
  funext zb
  simp [transversalZIdeal, zParities]

omit [Fintype ι] [DecidableEq ι] in
theorem card_steaneMeasLoc (Φ : Finset (SteaneMeasLoc ι L0)) :
    Φ.card = Φ.toLeft.card + Φ.toRight.toLeft.card + Φ.toRight.toRight.card := by
  have h1 := Φ.card_toLeft_add_card_toRight
  have h2 := Φ.toRight.card_toLeft_add_card_toRight
  omega

/-- **The Pauli branches of the Steane measurement circuit realize the frame Steane measurement**
`PauliFrame.steaneMeas` (Gottesman, Section 12.3.2). Let the Pauli branches of the preparation
circuit `P0` realize a frame preparation gadget `A` of `|0̄⟩`. For every record `m`, every Pauli
branch of the Steane measurement circuit on a fault path `Φ` realizes `steaneMeas C H δ A` with
`#Φ` faults, for the ideal logical `Z` measurement `zParityProj C` and the reported outcome
`zOutcome C H δ m` (the logical parities of the decoded record). -/
theorem steaneMeasCircuit_realizesNDMeas (C : CSSCode ι) (H : Matrix ρ ι F2)
    (δ : (ρ → F2) → ι → F2) {Φ0 : Type*} {A : PrepGadget ι Φ0}
    {P0 : LocGadget ι L0 ((ι → F2) → ℂ)}
    (hP0 : ∀ (Ψ : Finset L0) (Pf : L0 → Pauli ι), P0.IsPauliFault Ψ Pf →
      RealizesPrep A Ψ.card (zeroState C) (P0.pauliBranch Pf))
    (m : ι → F2) {Φ : Finset (SteaneMeasLoc ι L0)} {Pf : SteaneMeasLoc ι L0 → Pauli (ι ⊕ ι)}
    (hPf : (steaneMeasCircuit P0 m).IsPauliFault Φ Pf) :
    RealizesNDMeas C.toStabCode (steaneMeas C H δ A) (transversalZIdeal C) (zParityProj C)
      Φ.card (zOutcome C H δ m) ((steaneMeasCircuit P0 m).pauliBranch Pf) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  obtain ⟨φa, hφa, ca, hca⟩ := ancPrep_pauli hP0 (Ψ := Φ.toLeft) (Pf := fun l => Pf (Sum.inl l))
    (fun l hl => hPf1 _ (by simpa using hl)) (fun l hl => hPf2 _ (by simpa using hl))
  set G := lprod fun i => Pf (Sum.inr (Sum.inl i))
  set M := lprod fun i => Pf (Sum.inr (Sum.inr i))
  have hG1 : ∀ i ∈ Φ.toRight.toLeft, (Pf (Sum.inr (Sum.inl i))).support ⊆
      {Sum.inl i, Sum.inr i} := fun i hi => hPf1 _ (by simpa using hi)
  have hG2 : ∀ i ∉ Φ.toRight.toLeft, Pf (Sum.inr (Sum.inl i)) = 1 :=
    fun i hi => hPf2 _ (by simpa using hi)
  have hM1 : ∀ i ∈ Φ.toRight.toRight, (Pf (Sum.inr (Sum.inr i))).support ⊆ {Sum.inr i} :=
    fun i hi => hPf1 _ (by simpa using hi)
  have hM2 : ∀ i ∉ Φ.toRight.toRight, Pf (Sum.inr (Sum.inr i)) = 1 :=
    fun i hi => hPf2 _ (by simpa using hi)
  have hMd : ∀ i, M.x (Sum.inl i) = 0 ∧ M.z (Sum.inl i) = 0 := fun i =>
    lprod_eq_zero_of hM1 hM2 (by intro l _ h; simp at h)
  -- the frame branch and its number of faults
  set φ : SteaneMeasFaults ι Φ0 := ⟨φa, siteSymp Sum.inl G, siteSymp Sum.inr G,
    fun i => M.x (Sum.inr i)⟩ with hφdef
  have hcount : (steaneMeas C H δ A).faults φ ≤ Φ.card := by
    have c1 : gateCount (siteSymp Sum.inl G) (siteSymp Sum.inr G) ≤ Φ.toRight.toLeft.card :=
      Finset.card_le_card (Finset.union_subset
        (support_siteSymp_lprod_subset hG1 hG2 (by
          intro i q hq j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> simp_all))
        (support_siteSymp_lprod_subset hG1 hG2 (by
          intro i q hq j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> simp_all)))
    have c2 : hammingNorm (fun i => M.x (Sum.inr i)) ≤ Φ.toRight.toRight.card :=
      (Symp.hammingNorm_x_le_weight (siteSymp Sum.inr M)).trans (Finset.card_le_card
        (support_siteSymp_lprod_subset hM1 hM2 (by
          intro i q hq j hj
          rw [Finset.mem_singleton] at hq
          subst hq
          simpa using hj.symm)))
    have hc := card_steaneMeasLoc Φ
    change A.faults φa + gateCount (siteSymp Sum.inl G) (siteSymp Sum.inr G) +
      hammingNorm (fun i => M.x (Sum.inr i)) ≤ Φ.card
    omega
  -- the value of the branch
  have hbranch : ∀ (E : Pauli ι) (χ : (ι → F2) → ℂ),
      (steaneMeasCircuit P0 m).pauliBranch Pf *ᵥ (Pauli.toMatrix E *ᵥ χ) =
        (ca * (Pauli.phaseChar (steaneMeasTotal G M E (A.out φa)).phase *
          sgn ((fun i => (steaneMeasTotal G M E (A.out φa)).z (Sum.inr i)) ⬝ᵥ
            (m + fun i => (steaneMeasTotal G M E (A.out φa)).x (Sum.inr i))))) •
          (Pauli.toMatrix (pullP0 Sum.inl (steaneMeasTotal G M E (A.out φa))) *ᵥ
            fun d => χ d * zeroState C (d + (m + fun i =>
              (steaneMeasTotal G M E (A.out φa)).x (Sum.inr i)))) := by
    intro E χ
    have hbody : steaneMeasBody (fun l => Pauli.toMatrix (Pf (Sum.inr l))) =
        Pauli.toMatrix M * 1 * (Pauli.toMatrix G * cnotMat2) := by
      simp only [steaneMeasBody, mlSumElim_apply, seqBilQ, LinearMap.flip_apply,
        LinearMap.mul_apply', layerQ_pauli]
      rfl
    rw [steaneMeasCircuit, measCircuit_pauliBranch, hbody, hca, map_smul, Matrix.mul_smul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, embed2_mulVec]
    simp only [Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [steaneMeas_chain, smul_smul]
  have hframe : ∀ E : Pauli ι, pullP0 Sum.inl (steaneMeasTotal G M E (A.out φa)) =
      GenPauli.ofSymp (E.toSymp + Symp.mk 0 (Symp.z (A.out φa)) + siteSymp Sum.inl G) := by
    intro E
    ext i
    · simp only [pullP0_x, Function.comp_apply, steaneMeasTotal, GenPauli.mul_x, cnot2Conj,
        cnot2, glueP, Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, GenPauli.ofSymp_x,
        map_add, Pi.add_apply, GenPauli.x_toSymp, Symp.x_mk, x_siteSymp,
        (hMd i).1, add_zero, zero_add]
      ring
    · simp only [pullP0_z, Function.comp_apply, steaneMeasTotal, GenPauli.mul_z, cnot2Conj,
        cnot2Adj, glueP, Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr,
        GenPauli.ofSymp_z, map_add, Pi.add_apply, GenPauli.z_toSymp, Symp.z_mk, z_siteSymp,
        (hMd i).2, zero_add]
      ring
    · rfl
  have hrec : ∀ E : Pauli ι, (m + fun i => (steaneMeasTotal G M E (A.out φa)).x (Sum.inr i)) +
      (Symp.x (A.out φa) + Symp.x E.toSymp + Symp.x (siteSymp Sum.inr G)) +
        (fun i => M.x (Sum.inr i)) = m := by
    intro E
    have hx : (fun i => (steaneMeasTotal G M E (A.out φa)).x (Sum.inr i)) =
        (fun i => M.x (Sum.inr i)) + Symp.x (siteSymp Sum.inr G) +
          (Symp.x (A.out φa) + Symp.x E.toSymp) := by
      funext i
      simp only [Pi.add_apply, steaneMeasTotal, GenPauli.mul_x, cnot2Conj, cnot2, glueP,
        Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, GenPauli.ofSymp_x,
        GenPauli.x_toSymp, x_siteSymp]
    rw [hx]
    f2_abel
  intro E
  by_cases hm' : (m + fun i => (steaneMeasTotal G M E (A.out φa)).x (Sum.inr i)) ∈ C.C_Z.dual
  · refine ⟨⟨_, hm'⟩, φ, hcount, ca * (Pauli.phaseChar (steaneMeasTotal G M E (A.out φa)).phase *
      sgn ((fun i => (steaneMeasTotal G M E (A.out φa)).z (Sum.inr i)) ⬝ᵥ
        (m + fun i => (steaneMeasTotal G M E (A.out φa)).x (Sum.inr i)))), fun _ => ?_,
      fun χ hχ => ?_⟩
    · funext zb
      change (zb : ι → F2) ⬝ᵥ correct H δ (_ + (Symp.x (A.out φa) + Symp.x E.toSymp +
        Symp.x (siteSymp Sum.inr G)) + fun i => M.x (Sum.inr i)) = _
      rw [hrec E]
      rfl
    · rw [hbranch, coset_zeroState_eq hχ, hframe, transversalZIdeal_zero]
      simp only [hm', ↓reduceIte]
      rfl
  · refine ⟨0, φ, hcount, 0, fun h => absurd rfl h, fun χ hχ => ?_⟩
    rw [hbranch, coset_zeroState_eq hχ]
    simp only [hm', ↓reduceIte, Matrix.mulVec_zero, smul_zero, zero_smul]

end SteaneMeas

/-! ### Theorem 12.5, Steane measurement, in Hilbert space -/

section SteaneMeasHilbert

variable {ι L0 ρ lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Theorem 12.5 for Steane measurement in Hilbert space, arbitrary CP faults** (eqs. (12.30)
and (12.31)). Let `C` be a CSS code of distance at least `2 t + 1`, `δ` a bounded syndrome
decoder for a check matrix `H` of `C_Z^⊥`, and `P0` a preparation circuit of `|0̄⟩` whose Pauli
branches realize a frame preparation gadget `A` satisfying PPP and PCP. For every record `m`, every
fault path `Φ` of the Steane measurement circuit (preparation, gate and measurement locations) and
every choice of Kraus operators of arbitrary CP maps at the locations of `Φ`, the Kraus operator
of the noisy circuit, which reports the decoded logical `Z` outcome `zOutcome C H δ m`, satisfies
the Hilbert non-destructive MCP for the ideal projector onto that outcome and the Hilbert MPP,
with `#Φ` faults, for every frame of least weight. -/
theorem steaneMeasCircuit_hilbert [Fintype κ] [DecidableEq κ] (C : CSSCode ι)
    {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2} {Φ0 : Type*} {A : PrepGadget ι Φ0}
    (hH : LinearCode.ofCheck H = C.C_Z.dual) (hd : C.toStabCode.DistGE (2 * t + 1))
    (hδ : IsWordDecoder H t δ) (hAP : A.IsPPP C.toStabCode.hat t) (hAC : A.IsPCP (zeroHat C) t)
    [Finite L0] {P0 : LocGadget ι L0 ((ι → F2) → ℂ)}
    (hP0 : ∀ (Ψ : Finset L0) (Pf : L0 → Pauli ι), P0.IsPauliFault Ψ Pf →
      RealizesPrep A Ψ.card (zeroState C) (P0.pauliBranch Pf))
    (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (m : ι → F2) {Φ : Finset (SteaneMeasLoc ι L0)} {Aty : SteaneMeasLoc ι L0 → Type*}
    {K : ∀ l, Aty l → Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ}
    (hK : (steaneMeasCircuit P0 m).IsKrausFault Φ K) (a : ∀ l, Aty l) :
    Gadget.IsNDMCPH F z t (zParityProj C (zOutcome C H δ m))
        ((steaneMeasCircuit P0 m).krausOp K a) Φ.card ∧
      Gadget.IsMPPH C.toStabCode t ((steaneMeasCircuit P0 m).krausOp K a) Φ.card := by
  have hPm : ∀ ω, ∀ χ ∈ C.toStabCode.codeSpace, zParityProj C ω *ᵥ χ ∈ C.toStabCode.codeSpace :=
    fun ω _ hχ => zParityProj_mulVec_mem_codeSpace C ω hχ
  refine ⟨Gadget.mem_ndmcpSpace.1 ((steaneMeasCircuit P0 m).krausOp_mem_of_forall_pauli
    (fun Pf hPf => Gadget.mem_ndmcpSpace.2
      ((steaneMeasCircuit_realizesNDMeas C H δ hP0 m hPf).isNDMCPH F z hMin hd
        (steaneMeas_isNDMCP hH hd hδ hAP hAC) hPm
        (fun ω w hw => ⟨_, fun χ hχ => toMatrix_ofSymp_zParityProj hw ω hχ⟩))) hK a),
    Gadget.mem_mppSpace.1 ((steaneMeasCircuit P0 m).krausOp_mem_of_forall_pauli
    (fun Pf hPf => Gadget.mem_mppSpace.2
      ((steaneMeasCircuit_realizesNDMeas C H δ hP0 m hPf).isMPPH F z hMin
        (steaneMeas_isMPP hd hAP hAC) hPm)) hK a)⟩

/-- **Theorem 12.5 for Steane measurement in Hilbert space, unconditionally.** Every CSS code of
distance at least `2 t + 1` has a check matrix `H` of `C_Z^⊥` such that the Steane measurement
circuit with the minimum-weight decoder and the ancilla `|0̄⟩` from its ideal preparation followed
by a fault location on each qubit satisfies the Hilbert non-destructive MCP and MPP: for every
record, every fault path `Φ` and every choice of Kraus operators of arbitrary CP maps at the
locations of `Φ`, with `#Φ` faults, for every frame of least weight. -/
theorem exists_steaneMeasCircuit_hilbert [Fintype κ] [DecidableEq κ] (C : CSSCode ι) {t : ℕ}
    (hd : C.toStabCode.DistGE (2 * t + 1)) :
    ∃ (r : ℕ) (H : Matrix (Fin r) ι F2), LinearCode.ofCheck H = C.C_Z.dual ∧
      ∀ (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState), F.IsMinWeight →
        ∀ (m : ι → F2) (Φ : Finset (SteaneMeasLoc ι ι)) (Aty : SteaneMeasLoc ι ι → Type*)
          (K : ∀ l, Aty l → Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ),
          (steaneMeasCircuit (idealPrep (zeroState C)) m).IsKrausFault Φ K →
          ∀ a : ∀ l, Aty l,
            Gadget.IsNDMCPH F z t (zParityProj C (zOutcome C H (LinearCode.minWeightDecoder H) m))
              ((steaneMeasCircuit (idealPrep (zeroState C)) m).krausOp K a) Φ.card ∧
            Gadget.IsMPPH C.toStabCode t
              ((steaneMeasCircuit (idealPrep (zeroState C)) m).krausOp K a) Φ.card := by
  have hle : Module.finrank F2 C.C_Z.dual ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card F2).le
  obtain ⟨H, -, hH⟩ := LinearCode.exists_check C.C_Z.dual
    (r := Fintype.card ι - Module.finrank F2 C.C_Z.dual) (by omega)
  exact ⟨_, H, hH, fun F z hMin m Φ Aty K hK a => steaneMeasCircuit_hilbert C hH hd
    (isWordDecoder_minWeightDecoder H t) (PrepGadget.idealWithError_isPPP t)
    (PrepGadget.idealWithError_isPCP _ t) (fun _ _ hPf => idealPrep_realizesPrep _ hPf) F z hMin
    m hK a⟩

end SteaneMeasHilbert

/-! ### Knill measurement as a circuit -/

section KnillMeas

variable {ι L0 κ' : Type*} [Fintype ι] [DecidableEq ι]

/-- The projector of the ideal measurement of a Hermitian Pauli `g` onto the outcome `b`
(eigenvalue `(-1)^b`): `(1 + (-1)^b g) / 2`. -/
noncomputable def pauliProj (g : Pauli ι) (b : F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  (1 / 2 : ℂ) • (1 + sgn b • Pauli.toMatrix g)

theorem pauliProj_zero_add_one (g : Pauli ι) :
    pauliProj g 0 + pauliProj g 1 = 1 := by
  rw [pauliProj, pauliProj, sgn_zero, sgn_one, ← smul_add]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, one_smul, neg_one_smul, Matrix.neg_apply,
    smul_eq_mul]
  ring

/-- A Hermitian Pauli acts on the range of its projector onto `b` as the sign `(-1)^b`. -/
theorem toMatrix_mul_pauliProj {g : Pauli ι} (hg : g.IsHermitian) (b : F2) :
    Pauli.toMatrix g * pauliProj g b = sgn b • pauliProj g b := by
  have h2 := Pauli.toMatrix_mul_self_of_isHermitian hg
  rw [pauliProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h2,
    smul_comm (sgn b) (1 / 2 : ℂ), smul_add (sgn b), smul_smul (sgn b) (sgn b), sgn_mul_self,
    one_smul, add_comm (Pauli.toMatrix g)]

/-- **The transversal Bell amplitude.** After the transversal `CNOT` from the data to the ancilla,
the `X` measurement of the data with the record `mz` and the `Z` measurement of the ancilla with
the record `mx` give the amplitude `2^{-n/2} α ⬝ (X^{mx} Z^{mz} ψ)` (a bilinear pairing of the
ancilla `α` with the data `ψ`). -/
theorem knillMeas_ideal (mx mz : ι → F2) (ψ α : (ι → F2) → ℂ) :
    rowX mz *ᵥ (measZ mx *ᵥ (cnotMat2 *ᵥ tensor (Equiv.refl (ι ⊕ ι)) ψ α)) =
      fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι *
        (α ⬝ᵥ (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk mx mz)) *ᵥ ψ)) := by
  funext u
  rw [rowX_mulVec, dotProduct, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight mx)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [measZ_mulVec, cnotMat2, permMat_mulVec, Function.comp_apply, toMatrix_mulVec_apply]
  simp only [tensor, Equiv.refl_apply, cnot2, Sum.elim_inl, Sum.elim_inr, add_zero,
    Equiv.coe_addRight, GenPauli.ofSymp_phase, GenPauli.ofSymp_x, GenPauli.ofSymp_z, Symp.x_mk,
    Symp.z_mk, AddChar.map_zero_eq_one, one_mul, hadRow, add_assoc, f2_add_self]
  have e : (fun i => mx i + d i) = d + mx := by
    funext i
    exact add_comm _ _
  rw [e]
  ring

/-- **Bell amplitudes of a codeword.** Let the ancilla `α` be fixed by the transposes of the
stabilizers and of a Hermitian Pauli `g` with vector `P` in the normalizer. The bilinear pairing
of `α` with `X^{ρx} Z^{ρz} χ`, `χ` a codeword, vanishes unless the record `ρ` lies in the
normalizer, and only the projection of `χ` onto the eigenvalue `(-1)^{form ρ P}` of `g`
contributes. -/
theorem bell_amplitude {S : StabCode ι} {g : Pauli ι} (hg : g.IsHermitian)
    {α : (ι → F2) → ℂ} (hαS : ∀ h ∈ S, (Pauli.toMatrix h)ᵀ *ᵥ α = α)
    (hαg : (Pauli.toMatrix g)ᵀ *ᵥ α = α) {χ : (ι → F2) → ℂ} (hχ : χ ∈ S.codeSpace)
    (ρ : Symp ι F2) :
    (ρ ∉ Symp.dual S.hat → α ⬝ᵥ (Pauli.toMatrix (GenPauli.ofSymp ρ) *ᵥ χ) = 0) ∧
      α ⬝ᵥ (Pauli.toMatrix (GenPauli.ofSymp ρ) *ᵥ χ) =
        α ⬝ᵥ (Pauli.toMatrix (GenPauli.ofSymp ρ) *ᵥ
          (pauliProj g (Symp.form ρ g.toSymp) *ᵥ χ)) := by
  have hpair : ∀ (h : Pauli ι), (Pauli.toMatrix h)ᵀ *ᵥ α = α → ∀ v,
      α ⬝ᵥ (Pauli.toMatrix h *ᵥ v) = α ⬝ᵥ v := by
    intro h hh v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hh]
  have hsign : ∀ (h : Pauli ι) (v : (ι → F2) → ℂ),
      Pauli.toMatrix h * Pauli.toMatrix (GenPauli.ofSymp ρ) =
        sgn (Symp.form h.toSymp ρ) • (Pauli.toMatrix (GenPauli.ofSymp ρ) * Pauli.toMatrix h) := by
    intro h _
    rcases F2.eq_zero_or_eq_one (Symp.form h.toSymp ρ) with h0 | h1
    · rw [h0, sgn_zero, one_smul]
      exact Pauli.toMatrix_mul_eq_iff.2 (by rw [GenPauli.toSymp_ofSymp]; exact h0)
    · rw [h1, sgn_one, neg_one_smul]
      exact Pauli.toMatrix_mul_eq_neg_iff.2 (by rw [GenPauli.toSymp_ofSymp]; exact h1)
  refine ⟨fun hρ => ?_, ?_⟩
  · rw [Symp.mem_dual] at hρ
    push Not at hρ
    obtain ⟨w, hw, hwρ⟩ := hρ
    obtain ⟨h, hh, rfl⟩ := StabCode.mem_hat.1 hw
    have e1 := hpair h (hαS h hh) (Pauli.toMatrix (GenPauli.ofSymp ρ) *ᵥ χ)
    rw [Matrix.mulVec_mulVec, hsign h χ, F2.eq_one_of_ne_zero hwρ, sgn_one, neg_one_smul,
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, StabCode.mem_codeSpace.1 hχ h hh,
      dotProduct_neg] at e1
    exact CharZero.eq_neg_self_iff.1 e1.symm
  · have hb : ∀ b : F2, b ≠ Symp.form ρ g.toSymp →
        α ⬝ᵥ (Pauli.toMatrix (GenPauli.ofSymp ρ) *ᵥ (pauliProj g b *ᵥ χ)) = 0 := by
      intro b hb
      have hs : sgn (Symp.form ρ g.toSymp) * sgn b = -1 := by
        rw [← sgn_add]
        rcases F2.eq_zero_or_eq_one (Symp.form ρ g.toSymp) with h0 | h0 <;>
          rcases F2.eq_zero_or_eq_one b with h1 | h1 <;> simp_all [sgn_one]
      have e1 := hpair g hαg (Pauli.toMatrix (GenPauli.ofSymp ρ) *ᵥ (pauliProj g b *ᵥ χ))
      rw [Matrix.mulVec_mulVec, hsign g χ, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (M := Pauli.toMatrix g), toMatrix_mul_pauliProj hg,
        Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, dotProduct_smul, Symp.form_comm, hs,
        neg_one_smul] at e1
      exact CharZero.neg_eq_self_iff.1 e1
    have hsplit : χ = pauliProj g 0 *ᵥ χ + pauliProj g 1 *ᵥ χ := by
      rw [← Matrix.add_mulVec, pauliProj_zero_add_one, Matrix.one_mulVec]
    conv_lhs => rw [hsplit]
    rw [Matrix.mulVec_add, dotProduct_add]
    rcases F2.eq_zero_or_eq_one (Symp.form ρ g.toSymp) with h0 | h0 <;> rw [h0] <;>
      [rw [hb 1 (by rw [h0]; decide), add_zero]; rw [hb 0 (by rw [h0]; decide), zero_add]]

/-- The locations of the Knill measurement circuit: those of the ancilla preparation, then one
location on each site for the transversal `CNOT`, the `X` measurement of the data and the `Z`
measurement of the ancilla. -/
abbrev KnillMeasLoc (ι L0 : Type*) := L0 ⊕ (ι ⊕ (ι ⊕ ι))

/-- The qubits of the locations of the Knill measurement circuit. -/
def knillMeasSupp (P0 : LocGadget ι L0 ((ι → F2) → ℂ)) : KnillMeasLoc ι L0 → Finset (ι ⊕ ι)
  | Sum.inl l => (P0.supp l).image Sum.inr
  | Sum.inr (Sum.inl i) => {Sum.inl i, Sum.inr i}
  | Sum.inr (Sum.inr (Sum.inl i)) => {Sum.inl i}
  | Sum.inr (Sum.inr (Sum.inr i)) => {Sum.inr i}

/-- The operator of the Knill measurement circuit between the ancilla preparation and the final
measurements: the transversal `CNOT` and its faults, the faults of the data `X` measurement and
of the ancilla `Z` measurement: `N ↦ Mz Mx G U`. -/
noncomputable def knillMeasBody :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι ⊕ (ι ⊕ ι) => Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ)
      (Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ) :=
  mlSumElim seqBilQ (layerQ (L := ι) cnotMat2)
    (mlSumElim seqBilQ (layerQ (L := ι) 1) (layerQ (L := ι) 1))

/-- **The Knill measurement circuit in Hilbert space** for the Bell record `(mx | mz)` (Gottesman,
Section 12.4.2, Figure 12.14): the preparation circuit `P0` produces the ancilla (a logical
eigenstate), a transversal `CNOT` goes from the data block to the ancilla block, the data block is
measured transversally in the `X` basis (record `mz`) and the ancilla in the `Z` basis (record
`mx`). The value is the Kraus operator for the record, a linear functional of the data. -/
noncomputable def knillMeasCircuit (P0 : LocGadget ι L0 ((ι → F2) → ℂ)) (mx mz : ι → F2) :
    LocGadget (ι ⊕ ι) (KnillMeasLoc ι L0) (Matrix Unit (ι → F2) ℂ) :=
  measCircuit (knillMeasSupp P0) (ancPrep P0) knillMeasBody (rowX mz * measZ mx)

/-- The total Pauli operator of a Pauli branch of the Knill measurement circuit. -/
def knillMeasTotal (G Mx Mz : Pauli (ι ⊕ ι)) (E : Pauli ι) (a : Symp ι F2) : Pauli (ι ⊕ ι) :=
  Mz * Mx * G * cnot2Conj (glueP (Equiv.refl (ι ⊕ ι)) E (GenPauli.ofSymp a))

/-- The Bell record of a Pauli branch: the measured record shifted by the total Pauli operator. -/
def knillMeasRecord (mx mz : ι → F2) (T : Pauli (ι ⊕ ι)) : Symp ι F2 :=
  Symp.mk (mx + fun i => T.x (Sum.inr i)) (mz + fun i => T.z (Sum.inl i))

/-- **The Knill measurement circuit on a Pauli branch, in Hilbert space**: a sign times the Bell
amplitude of the shifted record. -/
theorem knillMeas_chain (mx mz : ι → F2) (G Mx Mz : Pauli (ι ⊕ ι)) (E : Pauli ι)
    (a : Symp ι F2) (χ α : (ι → F2) → ℂ) :
    rowX mz *ᵥ (measZ mx *ᵥ (Pauli.toMatrix Mz *ᵥ (Pauli.toMatrix Mx *ᵥ (Pauli.toMatrix G *ᵥ
      (cnotMat2 *ᵥ tensor (Equiv.refl (ι ⊕ ι)) (Pauli.toMatrix E *ᵥ χ) (frameState a α)))))) =
      fun _ => (Pauli.phaseChar (knillMeasTotal G Mx Mz E a).phase *
        sgn ((fun i => (knillMeasTotal G Mx Mz E a).z (Sum.inr i)) ⬝ᵥ
          (mx + fun i => (knillMeasTotal G Mx Mz E a).x (Sum.inr i))) *
        sgn (mz ⬝ᵥ fun i => (knillMeasTotal G Mx Mz E a).x (Sum.inl i)) *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι) *
        (α ⬝ᵥ (Pauli.toMatrix (GenPauli.ofSymp (knillMeasRecord mx mz
          (knillMeasTotal G Mx Mz E a))) *ᵥ χ)) := by
  rw [frameState, toMatrix_glueP_mulVec_tensor (Equiv.refl (ι ⊕ ι)) _
    (GenPauli.ofSymp_phase a), cnotMat2_mulVec_toMatrix, toMatrix_mulVec_toMatrix,
    toMatrix_mulVec_toMatrix, toMatrix_mulVec_toMatrix, measZ_mulVec_toMatrix,
    Matrix.mulVec_smul, rowX_mulVec_toMatrix, knillMeas_ideal]
  funext u
  simp only [Pi.smul_apply, smul_eq_mul, pullP0_phase, pullP0_x, pullP0_z,
    AddChar.map_zero_eq_one, one_mul, knillMeasRecord, knillMeasTotal, Function.comp_def]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem card_knillMeasLoc (Φ : Finset (KnillMeasLoc ι L0)) :
    Φ.card = Φ.toLeft.card + Φ.toRight.toLeft.card + Φ.toRight.toRight.toLeft.card +
      Φ.toRight.toRight.toRight.card := by
  have h1 := Φ.card_toLeft_add_card_toRight
  have h2 := Φ.toRight.card_toLeft_add_card_toRight
  have h3 := Φ.toRight.toRight.card_toLeft_add_card_toRight
  omega

/-- **The Pauli branches of the Knill measurement circuit realize the frame Knill measurement**
`PauliFrame.knillMeas` (Gottesman, Section 12.4.2). Let the ancilla `α` be fixed by the transposes
of the stabilizers and of a Hermitian Pauli `g` of the normalizer with vector `P`, and let the Pauli
branches of the preparation circuit `P0` realize a frame preparation gadget `A` of `α`. For every
Bell record `(mx | mz)`, every Pauli branch of the Knill measurement circuit on a fault path `Φ`
realizes `knillMeas S.hat M δ P A` with `#Φ` faults, for the ideal measurement of `g` and the
reported outcome `form (m + δ (syn M m)) P`, `m = (mx | mz)`. -/
theorem knillMeasCircuit_realizesMeas (S : StabCode ι) (M : κ' → Symp ι F2)
    (δ : (κ' → F2) → Symp ι F2) {g : Pauli ι} (hg : g.IsHermitian) {α : (ι → F2) → ℂ}
    (hαS : ∀ h ∈ S, (Pauli.toMatrix h)ᵀ *ᵥ α = α) (hαg : (Pauli.toMatrix g)ᵀ *ᵥ α = α)
    {Φ0 : Type*} {A : PrepGadget ι Φ0} {P0 : LocGadget ι L0 ((ι → F2) → ℂ)}
    (hP0 : ∀ (Ψ : Finset L0) (Pf : L0 → Pauli ι), P0.IsPauliFault Ψ Pf →
      RealizesPrep A Ψ.card α (P0.pauliBranch Pf))
    (mx mz : ι → F2) {Φ : Finset (KnillMeasLoc ι L0)} {Pf : KnillMeasLoc ι L0 → Pauli (ι ⊕ ι)}
    (hPf : (knillMeasCircuit P0 mx mz).IsPauliFault Φ Pf) :
    RealizesMeas S (knillMeas S.hat M δ g.toSymp A)
      (fun ρ₀ l => Symp.form ((ρ₀ : Symp ι F2) + l) g.toSymp) (pauliProj g) Φ.card
      (Symp.form (Symp.mk mx mz + δ (syn M (Symp.mk mx mz))) g.toSymp)
      ((knillMeasCircuit P0 mx mz).pauliBranch Pf) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  obtain ⟨φa, hφa, ca, hca⟩ := ancPrep_pauli hP0 (Ψ := Φ.toLeft) (Pf := fun l => Pf (Sum.inl l))
    (fun l hl => hPf1 _ (by simpa using hl)) (fun l hl => hPf2 _ (by simpa using hl))
  set G := lprod fun i => Pf (Sum.inr (Sum.inl i))
  set Mx := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))
  set Mz := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inr i)))
  have hG1 : ∀ i ∈ Φ.toRight.toLeft, (Pf (Sum.inr (Sum.inl i))).support ⊆
      {Sum.inl i, Sum.inr i} := fun i hi => hPf1 _ (by simpa using hi)
  have hG2 : ∀ i ∉ Φ.toRight.toLeft, Pf (Sum.inr (Sum.inl i)) = 1 :=
    fun i hi => hPf2 _ (by simpa using hi)
  have hX1 : ∀ i ∈ Φ.toRight.toRight.toLeft, (Pf (Sum.inr (Sum.inr (Sum.inl i)))).support ⊆
      {Sum.inl i} := fun i hi => hPf1 _ (by simpa using hi)
  have hX2 : ∀ i ∉ Φ.toRight.toRight.toLeft, Pf (Sum.inr (Sum.inr (Sum.inl i))) = 1 :=
    fun i hi => hPf2 _ (by simpa using hi)
  have hZ1 : ∀ i ∈ Φ.toRight.toRight.toRight, (Pf (Sum.inr (Sum.inr (Sum.inr i)))).support ⊆
      {Sum.inr i} := fun i hi => hPf1 _ (by simpa using hi)
  have hZ2 : ∀ i ∉ Φ.toRight.toRight.toRight, Pf (Sum.inr (Sum.inr (Sum.inr i))) = 1 :=
    fun i hi => hPf2 _ (by simpa using hi)
  have hMx : ∀ i, Mx.x (Sum.inr i) = 0 ∧ Mx.z (Sum.inr i) = 0 := fun i =>
    lprod_eq_zero_of hX1 hX2 (by intro l _ h; simp at h)
  have hMz : ∀ i, Mz.x (Sum.inl i) = 0 ∧ Mz.z (Sum.inl i) = 0 := fun i =>
    lprod_eq_zero_of hZ1 hZ2 (by intro l _ h; simp at h)
  -- the frame branch and its number of faults
  set φ : KnillMeasFaults ι Φ0 := ⟨φa, ⟨siteSymp Sum.inl G, siteSymp Sum.inr G,
    fun i => Mz.x (Sum.inr i), fun i => Mx.z (Sum.inl i)⟩⟩ with hφdef
  have hcount : (knillMeas S.hat M δ g.toSymp A).faults φ ≤ Φ.card := by
    have c1 : gateCount (siteSymp Sum.inl G) (siteSymp Sum.inr G) ≤ Φ.toRight.toLeft.card :=
      Finset.card_le_card (Finset.union_subset
        (support_siteSymp_lprod_subset hG1 hG2 (by
          intro i q hq j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> simp_all))
        (support_siteSymp_lprod_subset hG1 hG2 (by
          intro i q hq j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> simp_all)))
    have c2 : hammingNorm (fun i => Mz.x (Sum.inr i)) ≤ Φ.toRight.toRight.toRight.card :=
      (Symp.hammingNorm_x_le_weight (siteSymp Sum.inr Mz)).trans (Finset.card_le_card
        (support_siteSymp_lprod_subset hZ1 hZ2 (by
          intro i q hq j hj
          rw [Finset.mem_singleton] at hq
          subst hq
          simpa using hj.symm)))
    have c3 : hammingNorm (fun i => Mx.z (Sum.inl i)) ≤ Φ.toRight.toRight.toLeft.card :=
      (Symp.hammingNorm_z_le_weight (siteSymp Sum.inl Mx)).trans (Finset.card_le_card
        (support_siteSymp_lprod_subset hX1 hX2 (by
          intro i q hq j hj
          rw [Finset.mem_singleton] at hq
          subst hq
          simpa using hj.symm)))
    have hc := card_knillMeasLoc Φ
    change A.faults φa + (gateCount (siteSymp Sum.inl G) (siteSymp Sum.inr G) +
      hammingNorm (fun i => Mz.x (Sum.inr i)) + hammingNorm (fun i => Mx.z (Sum.inl i))) ≤
        Φ.card
    omega
  -- the value of the branch
  have hbranch : ∀ (E : Pauli ι) (χ : (ι → F2) → ℂ),
      (knillMeasCircuit P0 mx mz).pauliBranch Pf *ᵥ (Pauli.toMatrix E *ᵥ χ) =
        fun _ => (ca * (Pauli.phaseChar (knillMeasTotal G Mx Mz E (A.out φa)).phase *
          sgn ((fun i => (knillMeasTotal G Mx Mz E (A.out φa)).z (Sum.inr i)) ⬝ᵥ
            (mx + fun i => (knillMeasTotal G Mx Mz E (A.out φa)).x (Sum.inr i))) *
          sgn (mz ⬝ᵥ fun i => (knillMeasTotal G Mx Mz E (A.out φa)).x (Sum.inl i)) *
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι)) *
          (α ⬝ᵥ (Pauli.toMatrix (GenPauli.ofSymp (knillMeasRecord mx mz
            (knillMeasTotal G Mx Mz E (A.out φa)))) *ᵥ χ)) := by
    intro E χ
    have hbody : knillMeasBody (fun l => Pauli.toMatrix (Pf (Sum.inr l))) =
        Pauli.toMatrix Mz * 1 * (Pauli.toMatrix Mx * 1) * (Pauli.toMatrix G * cnotMat2) := by
      simp only [knillMeasBody, mlSumElim_apply, seqBilQ, LinearMap.flip_apply,
        LinearMap.mul_apply', layerQ_pauli]
      rfl
    rw [knillMeasCircuit, measCircuit_pauliBranch, hbody, hca, map_smul, Matrix.mul_smul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, embed2_mulVec]
    simp only [Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [knillMeas_chain]
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hrec : ∀ E : Pauli ι, knillMeasRecord mx mz (knillMeasTotal G Mx Mz E (A.out φa)) +
      bellRecord E.toSymp (A.out φa) φ.bell = Symp.mk mx mz := by
    intro E
    have hx : (fun i => (knillMeasTotal G Mx Mz E (A.out φa)).x (Sum.inr i)) =
        (fun i => Mz.x (Sum.inr i)) + Symp.x (siteSymp Sum.inr G) +
          (Symp.x (A.out φa) + Symp.x E.toSymp) := by
      funext i
      simp only [Pi.add_apply, knillMeasTotal, GenPauli.mul_x, cnot2Conj, cnot2, glueP,
        Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, GenPauli.ofSymp_x,
        GenPauli.x_toSymp, x_siteSymp, (hMx i).1, add_zero]
    have hz : (fun i => (knillMeasTotal G Mx Mz E (A.out φa)).z (Sum.inl i)) =
        (fun i => Mx.z (Sum.inl i)) + Symp.z (siteSymp Sum.inl G) +
          (Symp.z E.toSymp + Symp.z (A.out φa)) := by
      funext i
      simp only [Pi.add_apply, knillMeasTotal, GenPauli.mul_z, cnot2Conj, cnot2Adj, glueP,
        Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, GenPauli.ofSymp_z,
        GenPauli.z_toSymp, z_siteSymp, (hMz i).2, zero_add]
    apply Symp.ext_xz
    · simp only [map_add, knillMeasRecord, Symp.x_mk, bellRecord]
      rw [hx, show φ.bell.gateAnc = siteSymp Sum.inr G from rfl,
        show φ.bell.flipX = (fun i => Mz.x (Sum.inr i)) from rfl]
      f2_abel
    · simp only [map_add, knillMeasRecord, Symp.z_mk, bellRecord]
      rw [hz, show φ.bell.gateData = siteSymp Sum.inl G from rfl,
        show φ.bell.flipZ = (fun i => Mx.z (Sum.inl i)) from rfl]
      f2_abel
  intro E χ hχ hne
  set ρ := knillMeasRecord mx mz (knillMeasTotal G Mx Mz E (A.out φa))
  have hamp : α ⬝ᵥ (Pauli.toMatrix (GenPauli.ofSymp ρ) *ᵥ χ) ≠ 0 := by
    intro h0
    apply hne
    rw [hbranch]
    funext u
    rw [h0, mul_zero]
    rfl
  obtain ⟨hdual, hproj⟩ := bell_amplitude hg hαS hαg hχ ρ
  have hρ : ρ ∈ Symp.dual S.hat := by
    by_contra h
    exact hamp (hdual h)
  refine ⟨⟨ρ, hρ⟩, φ, hcount, ?_, ?_⟩
  · change Symp.form (ρ + bellRecord E.toSymp (A.out φa) φ.bell +
      δ (syn M (ρ + bellRecord E.toSymp (A.out φa) φ.bell))) g.toSymp = _
    rw [hrec]
  · intro h0
    apply hamp
    simp only [add_zero] at h0
    rw [hproj, h0, Matrix.mulVec_zero, dotProduct_zero]

end KnillMeas

/-! ### Theorem 12.6, Knill measurement, in Hilbert space -/

section KnillMeasHilbert

variable {ι L0 κ' lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Theorem 12.6 for Knill measurement in Hilbert space, arbitrary CP faults.** Let the
generators `M` span the stabilizer space of a code `S` of distance at least `2 t + 1`, `δ` a
syndrome decoder, `g` a Hermitian Pauli whose vector `P` is a logical operator, and `α` an ancilla
fixed by the transposes of the stabilizers and of `g` (for `|0̄⟩` and a logical `Z`, `g` and the
stabilizers are real). Let `P0` be a preparation circuit of `α` whose Pauli branches realize a frame
preparation gadget `A` satisfying PPP and PCP for a logical stabilizer state `T` (`V ≤ T ≤ N(S)`,
`P ∈ dual T`). For every Bell record `(mx | mz)`, every fault path `Φ` of the Knill measurement
circuit and every choice of Kraus operators of arbitrary CP maps at the locations of `Φ`, the
Kraus operator of the noisy circuit, which reports `form (m + δ (syn M m)) P`, satisfies the
Hilbert MCP for the projector of the ideal measurement of `g` onto that outcome, with `#Φ`
faults, for every frame of least weight. -/
theorem knillMeasCircuit_hilbert_isMCPH [Finite κ] {S : StabCode ι} {M : κ' → Symp ι F2}
    {t : ℕ} {δ : (κ' → F2) → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hδ : IsSympDecoder M t δ) {g : Pauli ι} (hg : g.IsHermitian)
    {T : Submodule F2 (Symp ι F2)} (hVT : S.hat ≤ T) (hT : T ≤ Symp.dual S.hat)
    (hP : g.toSymp ∈ Symp.dual T) {α : (ι → F2) → ℂ}
    (hαS : ∀ h ∈ S, (Pauli.toMatrix h)ᵀ *ᵥ α = α) (hαg : (Pauli.toMatrix g)ᵀ *ᵥ α = α)
    {Φ0 : Type*} {A : PrepGadget ι Φ0} (hAP : A.IsPPP S.hat t) (hAC : A.IsPCP T t) [Finite L0]
    {P0 : LocGadget ι L0 ((ι → F2) → ℂ)}
    (hP0 : ∀ (Ψ : Finset L0) (Pf : L0 → Pauli ι), P0.IsPauliFault Ψ Pf →
      RealizesPrep A Ψ.card α (P0.pauliBranch Pf))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (mx mz : ι → F2)
    {Φ : Finset (KnillMeasLoc ι L0)} {Aty : KnillMeasLoc ι L0 → Type*}
    {K : ∀ l, Aty l → Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ}
    (hK : (knillMeasCircuit P0 mx mz).IsKrausFault Φ K) (a : ∀ l, Aty l) :
    Gadget.IsMCPH F z t (pauliProj g (Symp.form (Symp.mk mx mz + δ (syn M (Symp.mk mx mz)))
      g.toSymp)) ((knillMeasCircuit P0 mx mz).krausOp K a) Φ.card :=
  Gadget.mem_mcpSpace.1 ((knillMeasCircuit P0 mx mz).krausOp_mem_of_forall_pauli
    (fun _ hPf => Gadget.mem_mcpSpace.2
      ((knillMeasCircuit_realizesMeas S M δ hg hαS hαg hP0 mx mz hPf).isMCPH F z hMin
        (knillMeas_isMCP S.hat_le_dual hM (StabCode.distGE_iff_frame.1 hd) hδ hVT hT hP hAP
          hAC))) hK a)

/-- **Theorem 12.6 for Knill measurement in Hilbert space, ideal ancilla preparation.** For every
stabilizer code of distance at least `2 t + 1`, every Hermitian logical Pauli `g` and every ancilla
`α` fixed by the transposes of the stabilizers and of `g`, the Knill measurement circuit with the
minimum-weight decoder (the whole stabilizer as generating family) and the ancilla from its ideal
preparation followed by a fault location on each qubit satisfies the Hilbert MCP for the ideal
measurement of `g`, for every Bell record, fault path and choice of Kraus operators of arbitrary
CP maps at the faulty locations. -/
theorem knillMeasCircuit_ideal_hilbert_isMCPH [Finite κ] (S : StabCode ι) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {g : Pauli ι} (hg : g.IsHermitian)
    (hgN : g.toSymp ∈ Symp.dual S.hat) {α : (ι → F2) → ℂ}
    (hαS : ∀ h ∈ S, (Pauli.toMatrix h)ᵀ *ᵥ α = α) (hαg : (Pauli.toMatrix g)ᵀ *ᵥ α = α)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (mx mz : ι → F2)
    {Φ : Finset (KnillMeasLoc ι ι)} {Aty : KnillMeasLoc ι ι → Type*}
    {K : ∀ l, Aty l → Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ}
    (hK : (knillMeasCircuit (idealPrep α) mx mz).IsKrausFault Φ K) (a : ∀ l, Aty l) :
    Gadget.IsMCPH F z t (pauliProj g (Symp.form (Symp.mk mx mz +
      minWeightSympDecoder (Subtype.val : S.hat → Symp ι F2)
        (syn (Subtype.val : S.hat → Symp ι F2) (Symp.mk mx mz))) g.toSymp))
      ((knillMeasCircuit (idealPrep α) mx mz).krausOp K a) Φ.card := by
  set T : Submodule F2 (Symp ι F2) := S.hat ⊔ Submodule.span F2 {g.toSymp}
  have hT : T ≤ Symp.dual S.hat :=
    sup_le S.hat_le_dual ((Submodule.span_le).2 (Set.singleton_subset_iff.2 hgN))
  have hP : g.toSymp ∈ Symp.dual T := by
    rw [Symp.mem_dual]
    intro w hw
    obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_add, LinearMap.add_apply, Symp.mem_dual.1 hgN v hv, map_smul, LinearMap.smul_apply,
      Symp.form_self, smul_zero, add_zero]
  exact knillMeasCircuit_hilbert_isMCPH (span_range_subtype_val S.hat) hd
    (isSympDecoder_minWeightSympDecoder _ t) hg le_sup_left hT hP hαS hαg
    (PrepGadget.idealWithError_isPPP t) (PrepGadget.idealWithError_isPCP _ t)
    (fun _ _ hPf => idealPrep_realizesPrep _ hPf) F z hMin mx mz hK a

/-- The transpose of a Pauli matrix: `(i^k X^x Z^z)ᵀ = (-1)^{x · z} i^k X^x Z^z`. -/
theorem transpose_toMatrix (P : Pauli ι) :
    (Pauli.toMatrix P)ᵀ = sgn (P.x ⬝ᵥ P.z) • Pauli.toMatrix P := by
  ext t s
  rw [Matrix.transpose_apply, Matrix.smul_apply, GenPauli.toMatrix_apply, GenPauli.toMatrix_apply,
    smul_eq_mul]
  by_cases h : t = s + P.x
  · have h' : s = t + P.x := by rw [h, add_assoc, f2_add_self, add_zero]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    change _ * sgn _ = sgn _ * (_ * sgn _)
    rw [h, dotProduct_add, sgn_add, dotProduct_comm P.z P.x]
    ring
  · have h' : ¬ s = t + P.x := fun h' => h (by rw [h', add_assoc, f2_add_self, add_zero])
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h),
      mul_zero]

/-- The encoded `|0̄⟩` of a CSS code is fixed by the transposes of the stabilizers. -/
theorem transpose_toMatrix_mulVec_zeroState {C : CSSCode ι} {h : Pauli ι}
    (hh : h ∈ C.toStabCode) : (Pauli.toMatrix h)ᵀ *ᵥ zeroState C = zeroState C := by
  classical
  obtain ⟨hx, hz, hph⟩ := CSSCode.mem_toStabCode.1 hh
  rw [transpose_toMatrix, dotProduct_comm, C.dotProduct_eq_zero' hx hz, sgn_zero, one_smul]
  funext u
  rw [toMatrix_mulVec_apply, hph]
  simp only [zeroState, AddChar.map_zero_eq_one, one_mul]
  have hmem : u + h.x ∈ C.C_X ↔ u ∈ C.C_X :=
    ⟨fun h' => by simpa [add_assoc, f2_add_self] using C.C_X.add_mem h' hx,
      fun h' => C.C_X.add_mem h' hx⟩
  by_cases hu : u ∈ C.C_X
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hmem.2 hu)), ite_eq_left_of_eq_true _ _ (eq_true hu),
      mul_one, LinearCode.mem_dual.1 (C.orth (C.C_X.add_mem hu hx)) _ hz, sgn_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hu (hmem.1 h'))),
      ite_eq_right_of_eq_false _ _ (eq_false hu), mul_zero]

/-- The encoded `|0̄⟩` of a CSS code is fixed by the transposes of the logical `Z` operators. -/
theorem transpose_toMatrix_ofZ_mulVec_zeroState {C : CSSCode ι} {zb : ι → F2}
    (hzb : zb ∈ C.C_X.dual) :
    (Pauli.toMatrix (Pauli.ofZ zb : Pauli ι))ᵀ *ᵥ zeroState C = zeroState C := by
  classical
  rw [transpose_toMatrix]
  simp only [GenPauli.ofZ_x, zero_dotProduct, sgn_zero, one_smul]
  funext u
  rw [toMatrix_mulVec_apply]
  simp only [GenPauli.ofZ_x, GenPauli.ofZ_z, GenPauli.ofZ_phase, AddChar.map_zero_eq_one,
    one_mul, add_zero, zeroState]
  by_cases hu : u ∈ C.C_X
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hu), dotProduct_comm, LinearCode.mem_dual.1 hzb _ hu,
      sgn_zero, one_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), mul_zero]

/-- **Knill measurement of a logical `Z` operator of a CSS code with the ancilla `|0̄⟩`**
(Gottesman, Section 12.4.2 and Theorem 12.6, in Hilbert space): for every CSS code of distance
at least `2 t + 1` and every `Z`-type logical operator `zb ∈ C_X^⊥`, the Knill measurement circuit
with the ancilla `|0̄⟩` from its ideal preparation with a fault location on each qubit satisfies the
Hilbert MCP for the ideal measurement of `Z^{zb}`, under arbitrary CP faults. -/
theorem knillMeasCircuit_zeroState_hilbert_isMCPH [Finite κ] (C : CSSCode ι) {t : ℕ}
    (hd : C.toStabCode.DistGE (2 * t + 1)) {zb : ι → F2} (hzb : zb ∈ C.C_X.dual)
    (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (mx mz : ι → F2) {Φ : Finset (KnillMeasLoc ι ι)} {Aty : KnillMeasLoc ι ι → Type*}
    {K : ∀ l, Aty l → Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ}
    (hK : (knillMeasCircuit (idealPrep (zeroState C)) mx mz).IsKrausFault Φ K)
    (a : ∀ l, Aty l) :
    Gadget.IsMCPH F z t (pauliProj (Pauli.ofZ zb) (Symp.form (Symp.mk mx mz +
      minWeightSympDecoder (Subtype.val : C.toStabCode.hat → Symp ι F2)
        (syn (Subtype.val : C.toStabCode.hat → Symp ι F2) (Symp.mk mx mz)))
        (Pauli.ofZ zb : Pauli ι).toSymp))
      ((knillMeasCircuit (idealPrep (zeroState C)) mx mz).krausOp K a) Φ.card :=
  knillMeasCircuit_ideal_hilbert_isMCPH C.toStabCode hd
    (Pauli.isHermitian_iff_phase.2 (by simp))
    (CSSCode.mem_dual_hat_toStabCode.2 ⟨by simp [C.C_Z.dual.zero_mem], by simpa using hzb⟩)
    (fun _ hh => transpose_toMatrix_mulVec_zeroState hh)
    (transpose_toMatrix_ofZ_mulVec_zeroState hzb) F z hMin mx mz hK a

end KnillMeasHilbert

end MeasCircuit

end PauliFrame
