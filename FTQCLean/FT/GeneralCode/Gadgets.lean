/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertLift
import FTQCLean.Quantum.Channel.Recovery
import FTQCLean.Quantum.Code.Distance

/-!
# Fault-tolerance properties for an arbitrary quantum error-correcting code

Gottesman's definitions of fault tolerance (Section 10.2) are stated for any QECC: a code
subspace `C`, its `r`-filter and its ideal decoder. The library states them for stabilizer codes
(`FTQCLean.FT.Gadgets`, `FTQCLean.FT.HilbertLift`, `FTQCLean.FT.FrameGadgets`), with filter and
decoder built from a stabilizer frame. This file states them for an arbitrary code `C` on a
register `X` (`QCode (∀ i, X i)`, qudits of any local dimensions) and proves that the stabilizer
definitions are instances.

* The `r`-filter (Definition 10.7) is the orthogonal projector onto `filterSpace C r`, the span of
  the codewords acted on by errors on at most `r` sites (`ManyBody.weightAtMostOperators`).
* An ideal decoder (Definition 10.8) is an encoder of `C` together with a quantum channel that
  corrects every error on at most `t` sites of an encoded state (`IsQECCWith`, Definition 2.1). It
  exists exactly when `C` has distance at least `2 t + 1`.
* The fault-tolerance properties of a Kraus branch of a gadget with `s` faults are the operator
  conditions of the library: GPP (eq. (10.11)) and ECRP (eq. (10.23)) are inclusions of filter
  spaces; GCP (eq. (10.13)), ECCP (eq. (10.24)) and the code-switching correctness are
  `DecodeCorrectWith`: each Kraus branch of the output decoder after the gadget, on the filtered
  states, is a combination of the Kraus branches of the input decoder followed by the logical
  operator; PCP (eq. (10.20)) says every decoder branch returns a multiple of the target state;
  the MCP (eq. (10.21)) says a branch reporting an outcome vanishes on the filtered states whose
  decoded logical states the ideal measurement cannot send to that outcome.

The key tool is `decodeCorrectWith_of_forall`, the linearity argument of the proof of
Proposition 11.1 made precise: the decoder outcome amplitudes of the corrupted encoders `E U`
determine them (trace preservation), so any gadget that sends every corrupted encoder to a
decodable one is ideal-decoder correct.

## Main definitions

* `QCode.errorRange U W`: the span of the corrupted encoded states `E (U x)`, `E ∈ W`.
* `QCode.DecodeCorrectWith`: ideal-decoder correctness between two decoders.
* `QCode.filterSpace C r`, `QCode.filterProj C r`: Definition 10.7.
* `QCode.MapsFilter`: propagation from the `r`-filter to the `s`-filter.
* `QCode.IdealDecoder C t L`: Definition 10.8.
* `QCode.IdealDecoder.IsFTGate` (Definitions 10.10–10.11), `IsFTPrep` (10.13–10.14),
  `MeasCorrect`, `IsFTMeas` (10.15), `IsFTEC` (10.16–10.18).
* `QCode.IdealDecoder.ftGateSpace`, `ftPrepSpace`, `ftMeasSpace`, `ftECSpace`: the properties as
  subspaces (Theorem 10.1).
* `StabCode.Frame.toIdealDecoder`: the ideal decoder of a stabilizer frame of least weight.

## Main statements

* `QCode.decodeCorrectWith_of_forall`: ideal-decoder correctness from the corrupted encoders.
* `QCode.DecodeCorrectWith.comp`, `QCode.IdealDecoder.IsFTGate.comp`: composition.
* `QCode.DecodeCorrectWith.map_eq`: for branches whose transition amplitudes form an isometry,
  the operator form gives the CP-map equation of the pictures (10.13), (10.24).
* `QCode.filterProj_mulVec_eq_self_iff` (eq. (10.7)), `QCode.filterSpace_zero`,
  `QCode.mulVec_mem_filterSpace_add`, `QCode.mapsFilter_iff_filterProj` (eq. (10.11)).
* `QCode.IdealDecoder.map_encode`, `QCode.IdealDecoder.map_conj` (eq. (10.8)),
  `QCode.IdealDecoder.nonempty_iff`: an ideal decoder for `t` errors exists iff the distance is
  at least `2 t + 1`.
* `QCode.IdealDecoder.isFTGate_encode`, `isFTGate_one`, `isFTPrep_encode`, `isFTMeas_mul_dec`,
  `isFTEC_encode_mul_dec`: the ideal gadgets satisfy the properties.
* `LocGadget.isFTGate_of_forall_pauli`, `isFTEC_of_forall_pauli`, `isFTPrep_of_forall_pauli`,
  `isFTMeas_of_forall_pauli`: Corollary 10.2 for an arbitrary code on qubits.
* `StabCode.errorSpace_eq_filterSpace`: the stabilizer `r`-filter is the general one.
* `Gadget.mapsErrorSpace_iff_mapsFilter`, `Gadget.idealDecodeCorrect_iff_decodeCorrect`,
  `Gadget.isGa_iff_isFTGate`, `Gadget.isFTECH_iff_isFTEC`, `Gadget.isPrep_iff_isFTPrep`,
  `Gadget.measCorrect_iff`, `Gadget.isMCPH_iff_isFTMeas`: the stabilizer properties are the
  general properties for the stabilizer ideal decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 10.2: Definitions 10.7, 10.8, 10.10, 10.11, 10.13–10.18, Theorem 10.1, Corollary 10.2;
Proposition 11.1 (the linearity step of its proof).
-/

open Matrix

namespace QCode

/-! ### Corrupted codewords and decoder correctness -/

section ErrorRange

variable {n L : Type*} [Fintype n] [Fintype L]

/-- The corrupted codewords of the encoder `U` under the errors of `W`: the span of the states
`E (U x)` with `E ∈ W` and `x` a logical state. For `W` the errors on at most `r` sites this is
the range of the `r`-filter (Gottesman, Definition 10.7). -/
def errorRange (U : Matrix n L ℂ) (W : Submodule ℂ (Matrix n n ℂ)) : Submodule ℂ (n → ℂ) :=
  Submodule.span ℂ {φ | ∃ E ∈ W, ∃ x : L → ℂ, φ = E *ᵥ (U *ᵥ x)}

theorem mulVec_mem_errorRange {U : Matrix n L ℂ} {W : Submodule ℂ (Matrix n n ℂ)}
    {E : Matrix n n ℂ} (hE : E ∈ W) (x : L → ℂ) : E *ᵥ (U *ᵥ x) ∈ errorRange U W :=
  Submodule.subset_span ⟨E, hE, x, rfl⟩

theorem errorRange_mono {U : Matrix n L ℂ} {W W' : Submodule ℂ (Matrix n n ℂ)} (h : W ≤ W') :
    errorRange U W ≤ errorRange U W' :=
  Submodule.span_mono fun _ ⟨E, hE, x, hφ⟩ => ⟨E, h hE, x, hφ⟩

end ErrorRange

section DecodeCorrect

variable {n n' n'' L L' L'' : Type} [Fintype n] [Fintype n'] [Fintype L]

/-- **Ideal-decoder correctness, operator form** (Gottesman, eq. (10.13), (10.14), (10.24) and
the code-switching variant). The operator `op` from the input system to the output system acts
as the logical operator `U` under the ideal decoders on the states filtered by `P`: for every
Kraus operator `Dout k` of the output decoder,
`Dout k * op * P = ∑ j, A k j • (U * Din j * P)` for one matrix `A` of transition amplitudes
between the decoder outcomes. Each Kraus branch of the decoded noisy gadget is a combination of
the Kraus branches of the ideal operation after decoding: the decoded logical state is acted on
by `U`, while the syndrome information kept by the decoders may be changed.

This is the reading of the pictures of Definitions 10.11 and 10.18 used throughout the library
(`Gadget.IdealDecodeCorrect` for stabilizer codes); it is linear in `op`, as Theorem 10.1
requires. -/
def DecodeCorrectWith (Din : KrausFamily n L) (P : Matrix n n ℂ) (Dout : KrausFamily n' L')
    (U : Matrix L' L ℂ) (op : Matrix n' n ℂ) : Prop :=
  ∃ A : Matrix Dout.Index Din.Index ℂ, ∀ k,
    Dout.op k * op * P = ∑ j, A k j • (U * Din.op j * P)

/-- The operators that are ideal-decoder correct, a subspace (Theorem 10.1). -/
def decodeCorrectSpace (Din : KrausFamily n L) (P : Matrix n n ℂ) (Dout : KrausFamily n' L')
    (U : Matrix L' L ℂ) : Submodule ℂ (Matrix n' n ℂ) where
  carrier := {op | DecodeCorrectWith Din P Dout U op}
  add_mem' {a b} ha hb := by
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B, fun k => ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.add_apply, add_smul]
  zero_mem' := ⟨0, fun k => by simp⟩
  smul_mem' c a ha := by
    obtain ⟨A, hA⟩ := ha
    refine ⟨c • A, fun k => ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hA, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

theorem mem_decodeCorrectSpace {Din : KrausFamily n L} {P : Matrix n n ℂ}
    {Dout : KrausFamily n' L'} {U : Matrix L' L ℂ} {op : Matrix n' n ℂ} :
    op ∈ decodeCorrectSpace Din P Dout U ↔ DecodeCorrectWith Din P Dout U op :=
  Iff.rfl

/-- **Composition** (the step of Proposition 11.2 and of the exRec lemmas): if `op₁` is correct
for `U₁` on the `P`-filtered states and maps them into the `P'`-filtered states, and `op₂` is
correct for `U₂` on the `P'`-filtered states, then `op₂ * op₁` is correct for `U₂ * U₁`. -/
theorem DecodeCorrectWith.comp [Fintype n''] [Fintype L'] {Din : KrausFamily n L} {P : Matrix n n ℂ}
    {Dmid : KrausFamily n' L'} {P' : Matrix n' n' ℂ} {Dout : KrausFamily n'' L''}
    {U₁ : Matrix L' L ℂ} {U₂ : Matrix L'' L' ℂ} {op₁ : Matrix n' n ℂ} {op₂ : Matrix n'' n' ℂ}
    (h₁ : DecodeCorrectWith Din P Dmid U₁ op₁) (hp : P' * op₁ * P = op₁ * P)
    (h₂ : DecodeCorrectWith Dmid P' Dout U₂ op₂) :
    DecodeCorrectWith Din P Dout (U₂ * U₁) (op₂ * op₁) := by
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  have hp' : P' * (op₁ * P) = op₁ * P := by rw [← Matrix.mul_assoc, hp]
  refine ⟨A₂ * A₁, fun k => ?_⟩
  calc Dout.op k * (op₂ * op₁) * P = (Dout.op k * op₂ * P') * (op₁ * P) := by
        simp only [Matrix.mul_assoc, hp']
    _ = ∑ m, A₂ k m • (U₂ * (Dmid.op m * op₁ * P)) := by
        rw [hA₂ k, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.smul_mul]
        simp only [Matrix.mul_assoc, hp']
    _ = ∑ j, (A₂ * A₁) k j • (U₂ * U₁ * Din.op j * P) := by
        simp only [hA₁, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul,
          Matrix.mul_apply, Finset.sum_smul]
        rw [Finset.sum_comm]
        simp only [Matrix.mul_assoc]

/-- **The channel form of ideal-decoder correctness** (the pictures (10.13), (10.24) as
equations of CP maps). Let the Kraus branches `op b` of a gadget be ideal-decoder correct with
transition amplitudes `A b` that together form an isometry, `∑ b, (A b)ᴴ A b = 1`. Then, on
`P`-filtered inputs, the gadget followed by the output decoder is the input decoder followed by
the logical operator `U`, as CP maps:
`Dout (G (P ρ Pᴴ)) = U Din (P ρ Pᴴ) Uᴴ`. -/
theorem DecodeCorrectWith.map_eq {Din : KrausFamily n L} [DecidableEq Din.Index]
    {P : Matrix n n ℂ} {Dout : KrausFamily n' L'} {U : Matrix L' L ℂ} {Bt : Type} [Fintype Bt]
    {op : Bt → Matrix n' n ℂ} {A : Bt → Matrix Dout.Index Din.Index ℂ}
    (hA : ∀ b k, Dout.op k * op b * P = ∑ j, A b k j • (U * Din.op j * P))
    (hiso : ∑ b, (A b)ᴴ * A b = 1) (ρ : Matrix n n ℂ) :
    ∑ b, Dout.map (op b * (P * ρ * Pᴴ) * (op b)ᴴ) = U * Din.map (P * ρ * Pᴴ) * Uᴴ := by
  have hcoef : ∀ j j', ∑ b, ∑ k, A b k j * star (A b k j') = if j' = j then 1 else 0 := by
    intro j j'
    have h := congrFun (congrFun hiso j') j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hk : ∀ b k, Dout.op k * (op b * (P * ρ * Pᴴ) * (op b)ᴴ) * (Dout.op k)ᴴ =
      (Dout.op k * op b * P) * ρ * (Dout.op k * op b * P)ᴴ := by
    intro b k
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hL : ∀ b, Dout.map (op b * (P * ρ * Pᴴ) * (op b)ᴴ) =
      ∑ k, ∑ j, ∑ j', (A b k j * star (A b k j')) •
        ((U * Din.op j * P) * ρ * (U * Din.op j' * P)ᴴ) := by
    intro b
    rw [KrausFamily.map_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hk, hA, conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hR : U * Din.map (P * ρ * Pᴴ) * Uᴴ =
      ∑ j, (U * Din.op j * P) * ρ * (U * Din.op j * P)ᴴ := by
    rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [hL, hR]
  set T : Din.Index → Din.Index → Matrix L' L' ℂ :=
    fun j j' => (U * Din.op j * P) * ρ * (U * Din.op j' * P)ᴴ
  calc ∑ b, ∑ k, ∑ j, ∑ j', (A b k j * star (A b k j')) • T j j'
      = ∑ b, ∑ j, ∑ k, ∑ j', (A b k j * star (A b k j')) • T j j' :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ j, ∑ b, ∑ k, ∑ j', (A b k j * star (A b k j')) • T j j' := by
        rw [Finset.sum_comm]
    _ = ∑ j, ∑ j', ∑ b, ∑ k, (A b k j * star (A b k j')) • T j j' := by
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ b, ∑ k, ∑ j', (A b k j * star (A b k j')) • T j j'
            = ∑ b, ∑ j', ∑ k, (A b k j * star (A b k j')) • T j j' :=
              Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ j', ∑ b, ∑ k, (A b k j * star (A b k j')) • T j j' := Finset.sum_comm
    _ = ∑ j, ∑ j', (∑ b, ∑ k, A b k j * star (A b k j')) • T j j' := by
        simp only [Finset.sum_smul]
    _ = ∑ j, T j j := by
        simp only [hcoef, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]

/-- **The corrupted codewords are orthogonal frames** (the step behind eq. (2.59)): if a
trace-preserving decoder `D` acts by scalars on the codewords of the encoder `U` and on the
corrupted codewords `E U`, then `Uᴴ E U` is a scalar matrix. -/
theorem exists_conjTranspose_mul_mul_eq_smul_one [DecidableEq n] [DecidableEq L]
    {U : Matrix n L ℂ} {D : KrausFamily n L} (hTP : D.IsTP) {E : Matrix n n ℂ}
    (h1 : ∀ j, ∃ a : ℂ, D.op j * U = a • 1) (hE : ∀ j, ∃ b : ℂ, D.op j * E * U = b • 1) :
    ∃ c : ℂ, Uᴴ * E * U = c • 1 := by
  choose a ha using h1
  choose b hb using hE
  have h := hTP.conjTranspose_mul_mul_eq_sum 1 E U U
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
  refine ⟨∑ j, star (a j) * b j, ?_⟩
  rw [h]
  simp only [ha, hb, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- A matrix is determined by its action on vectors. -/
private theorem eq_of_forall_mulVec {m : Type*} {A B : Matrix m n ℂ}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  PauliFrame.matrix_eq_of_forall_mulVec h

/-- **Ideal-decoder correctness from the corrupted codewords.** Let `Din` be a trace-preserving
decoder that undoes every error of the subspace `W` on the codewords of the encoder `Uenc`, up to
scalars: `Din j * E * Uenc` is a multiple of the identity for `E ∈ W`. Let `P` be any operator
whose range consists of corrupted codewords `E (Uenc x)`, `E ∈ W` (an `r`-filter). If every
Kraus branch of the output decoder after `op`, applied to every corrupted encoder `E * Uenc`, is a
multiple of the logical operator `U`, then `op` is ideal-decoder correct for `U` on the
`P`-filtered states.

This is the linearity argument of the proof of Proposition 11.1 (eqs. (11.4)–(11.7)): the
decoder outcome amplitudes `Din j * E * Uenc` determine the corrupted encoder `E * Uenc`
(trace preservation), so the output amplitudes are linear functions of them. -/
theorem decodeCorrectWith_of_forall [DecidableEq n] [DecidableEq L] [Nonempty L]
    {Uenc : Matrix n L ℂ} {Din : KrausFamily n L} (hTP : Din.IsTP)
    {W : Submodule ℂ (Matrix n n ℂ)} (hW : ∀ E ∈ W, ∀ j, ∃ c : ℂ, Din.op j * E * Uenc = c • 1)
    {P : Matrix n n ℂ} (hP : ∀ v, P *ᵥ v ∈ errorRange Uenc W) {Dout : KrausFamily n' L'}
    {U : Matrix L' L ℂ} {op : Matrix n' n ℂ}
    (h : ∀ E ∈ W, ∀ k, ∃ a : ℂ, Dout.op k * op * E * Uenc = a • U) :
    DecodeCorrectWith Din P Dout U op := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty L›
  -- the corrupted encoders `E * Uenc`, `E ∈ W`
  let μ : Matrix n n ℂ →ₗ[ℂ] Matrix n L ℂ :=
    { toFun := fun E => E * Uenc
      map_add' := fun E F => Matrix.add_mul E F Uenc
      map_smul' := fun c E => Matrix.smul_mul c E Uenc }
  let M : Submodule ℂ (Matrix n L ℂ) := W.map μ
  have hM : ∀ X ∈ M, ∀ j, Din.op j * X = (Din.op j * X) x₀ x₀ • (1 : Matrix L L ℂ) := by
    rintro _ ⟨E, hE, rfl⟩ j
    obtain ⟨c, hc⟩ := hW E hE j
    change Din.op j * (E * Uenc) = (Din.op j * (E * Uenc)) x₀ x₀ • 1
    rw [← Matrix.mul_assoc, hc]
    simp
  -- the decoder amplitudes, a linear map on `M`
  let c : M →ₗ[ℂ] (Din.Index → ℂ) :=
    { toFun := fun X j => (Din.op j * (X : Matrix n L ℂ)) x₀ x₀
      map_add' := fun X Y => by
        funext j
        simp [Matrix.mul_add]
      map_smul' := fun a X => by
        funext j
        simp [Matrix.mul_smul] }
  have hcX : ∀ X : M, ∀ j, Din.op j * (X : Matrix n L ℂ) = c X j • (1 : Matrix L L ℂ) :=
    fun X j => hM X X.property j
  -- the amplitudes determine the corrupted encoder (trace preservation)
  have hinj : LinearMap.ker c = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun X hX => ?_
    have h1 : (X : Matrix n L ℂ) = ∑ j, (Din.op j)ᴴ * (Din.op j * (X : Matrix n L ℂ)) := by
      have hTP' : ∑ j, (Din.op j)ᴴ * Din.op j = 1 := hTP
      rw [show (∑ j, (Din.op j)ᴴ * (Din.op j * (X : Matrix n L ℂ))) =
          (∑ j, (Din.op j)ᴴ * Din.op j) * (X : Matrix n L ℂ) by
            rw [Matrix.sum_mul]; simp only [Matrix.mul_assoc], hTP', Matrix.one_mul]
    refine Subtype.ext ?_
    rw [h1]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hcX X j, show c X j = 0 from congrFun hX j, zero_smul, Matrix.mul_zero]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective c hinj
  have hgc : ∀ X : M, g (c X) = X := fun X => LinearMap.congr_fun hg X
  -- the transition amplitudes
  have hA : ∀ k m, ∃ a : ℂ, Dout.op k * op * ((g (Pi.single m 1) : M) : Matrix n L ℂ) = a • U := by
    intro k m
    obtain ⟨E, hE, hEg⟩ := (g (Pi.single m 1)).property
    obtain ⟨a, ha⟩ := h E hE k
    refine ⟨a, ?_⟩
    rw [← hEg]
    change Dout.op k * op * (E * Uenc) = a • U
    rw [← Matrix.mul_assoc, ha]
  choose A hA using hA
  refine ⟨A, fun k => ?_⟩
  -- the identity on every corrupted encoder
  have hX : ∀ X : M, Dout.op k * op * (X : Matrix n L ℂ) = ∑ m, (c X m * A k m) • U := by
    intro X
    have hsum : c X = ∑ m, c X m • (Pi.single m 1 : Din.Index → ℂ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hXg : (X : Matrix n L ℂ) = ∑ m, c X m • ((g (Pi.single m 1) : M) : Matrix n L ℂ) := by
      conv_lhs => rw [← hgc X, hsum]
      simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
    rw [hXg, Matrix.mul_sum]
    simp only [Matrix.mul_smul, hA, smul_smul]
  -- the identity on every corrupted codeword
  have hvec : ∀ w ∈ errorRange Uenc W,
      Dout.op k *ᵥ (op *ᵥ w) = ∑ m, A k m • (U *ᵥ (Din.op m *ᵥ w)) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨E, hE, x, rfl⟩ := hφ
      let X : M := ⟨E * Uenc, E, hE, rfl⟩
      have h1 := congrArg (fun T => T *ᵥ x) (hX X)
      simp only [X, Matrix.sum_mulVec, Matrix.smul_mulVec] at h1
      have hl : Dout.op k *ᵥ (op *ᵥ (E *ᵥ (Uenc *ᵥ x))) = (Dout.op k * op * (E * Uenc)) *ᵥ x := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hl, h1]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hr : Din.op m *ᵥ (E *ᵥ (Uenc *ᵥ x)) = (Din.op m * (X : Matrix n L ℂ)) *ᵥ x := by
        simp only [X, Matrix.mulVec_mulVec]
      rw [hr, hcX X m, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul,
        mul_comm]
    | zero => simp
    | add v w _ _ hv hw =>
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hv, hw, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add]
    | smul a v _ hv =>
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hv, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm]
  refine eq_of_forall_mulVec fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvec _ (hP v), Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

end DecodeCorrect

/-! ### Definition 10.7: the `r`-filter -/

section Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **Definition 10.7: the range of the `r`-filter** of the code `C` (Gottesman, p. 166): the
span of the states `E ψ` with `ψ` a codeword and `E` an error on at most `r` sites. -/
def filterSpace (C : QCode (∀ i, X i)) (r : ℕ) : QCode (∀ i, X i) :=
  Submodule.span ℂ {φ | ∃ E ∈ ManyBody.weightAtMostOperators X r, ∃ ψ ∈ C, φ = E *ᵥ ψ}

/-- **Definition 10.7: the `r`-filter** of the code `C`, eq. (10.6): the orthogonal projector
onto `filterSpace C r`. -/
noncomputable def filterProj (C : QCode (∀ i, X i)) (r : ℕ) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  (filterSpace C r).projMatrix

variable {C : QCode (∀ i, X i)} {r s w : ℕ}

theorem mulVec_mem_filterSpace {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈
    ManyBody.weightAtMostOperators X r)
    {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ C) : E *ᵥ ψ ∈ filterSpace C r :=
  Submodule.subset_span ⟨E, hE, ψ, hψ, rfl⟩

/-- Every codeword passes the `r`-filter unchanged (Gottesman, p. 166). -/
theorem le_filterSpace (C : QCode (∀ i, X i)) (r : ℕ) : C ≤ filterSpace C r := fun ψ hψ => by
  simpa using mulVec_mem_filterSpace (ManyBody.one_mem_weightAtMostOperators r) hψ

theorem filterSpace_mono (C : QCode (∀ i, X i)) (h : r ≤ s) : filterSpace C r ≤ filterSpace C s :=
  Submodule.span_mono fun _ ⟨E, hE, ψ, hψ, hφ⟩ => ⟨E, ManyBody.weightAtMostOperators_mono h hE, ψ,
      hψ, hφ⟩

/-- The errors on no site are the scalars. -/
theorem exists_eq_smul_one_of_mem_siteErrors_zero {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators X 0) : ∃ c : ℂ, E = c • 1 := by
  rw [ManyBody.weightAtMostOperators_eq_span] at hE
  induction hE using Submodule.span_induction with
  | mem A hA => exact Matrix.opSupport_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hA))
  | zero => exact ⟨0, by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨a, rfl⟩ := hA
    obtain ⟨b, rfl⟩ := hB
    exact ⟨a + b, by rw [add_smul]⟩
  | smul c A _ hA =>
    obtain ⟨a, rfl⟩ := hA
    exact ⟨c * a, by rw [smul_smul]⟩

/-- The `0`-filter passes exactly the codewords. -/
@[simp]
theorem filterSpace_zero (C : QCode (∀ i, X i)) : filterSpace C 0 = C := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (le_filterSpace C 0)
  rintro _ ⟨E, hE, ψ, hψ, rfl⟩
  obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mem_siteErrors_zero hE
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact C.smul_mem c hψ

/-- An error on `w` sites moves a state through the `r`-filter into the `(r + w)`-filter. -/
theorem mulVec_mem_filterSpace_add {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators X w) {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ filterSpace C r) :
    E *ᵥ ψ ∈ filterSpace C (r + w) := by
  induction hψ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨F, hF, χ, hχ, rfl⟩ := hφ
    rw [Matrix.mulVec_mulVec]
    exact mulVec_mem_filterSpace (add_comm w r ▸ ManyBody.mul_mem_weightAtMostOperators hE hF) hχ
  | zero => simp
  | add φ χ _ _ h₁ h₂ =>
    rw [Matrix.mulVec_add]
    exact add_mem h₁ h₂
  | smul c φ _ h =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c h

theorem filterProj_mulVec_mem (C : QCode (∀ i, X i)) (r : ℕ) (ψ : (∀ i, X i) → ℂ) :
    filterProj C r *ᵥ ψ ∈ filterSpace C r :=
  Submodule.projMatrix_mulVec_mem _ ψ

/-- **Eq. (10.7):** a state passes the `r`-filter unchanged exactly when it is a superposition of
codewords with errors on at most `r` sites. -/
theorem filterProj_mulVec_eq_self_iff {ψ : (∀ i, X i) → ℂ} :
    filterProj C r *ᵥ ψ = ψ ↔ ψ ∈ filterSpace C r :=
  Submodule.projMatrix_mulVec_eq_self_iff _

theorem filterProj_isHermitian (C : QCode (∀ i, X i)) (r : ℕ) : (filterProj C r).IsHermitian :=
  Submodule.projMatrix_isHermitian _

@[simp]
theorem filterProj_mul_self (C : QCode (∀ i, X i)) (r : ℕ) :
    filterProj C r * filterProj C r = filterProj C r :=
  Submodule.projMatrix_mul_self _

/-- With an encoder, the `r`-filter space is the span of the corrupted encoded states. -/
theorem filterSpace_eq_errorRange {L : Type*} [Fintype L] [DecidableEq L] (U : Encoder C L)
    (r : ℕ) : filterSpace C r = errorRange U.toMatrix (ManyBody.weightAtMostOperators X r) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    obtain ⟨x, rfl⟩ := U.exists_eq_mulVec hψ
    exact mulVec_mem_errorRange hE x
  · rintro _ ⟨E, hE, x, rfl⟩
    exact mulVec_mem_filterSpace hE (U.mulVec_mem x)

/-! #### Propagation through the filters -/

/-- The operator `op` maps the `r`-filter space into the `s`-filter space (the error propagation
part of Definitions 10.10 and 10.13). -/
def MapsFilter (C : QCode (∀ i, X i)) (r s : ℕ) (op : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Prop :=
  ∀ ψ ∈ filterSpace C r, op *ᵥ ψ ∈ filterSpace C s

/-- **Eq. (10.11) as a projector identity:** `op` maps the `r`-filter space into the `s`-filter
space exactly when `Π_s op Π_r = op Π_r`. -/
theorem mapsFilter_iff_filterProj {op : Matrix (∀ i, X i) (∀ i, X i) ℂ} :
    MapsFilter C r s op ↔ filterProj C s * op * filterProj C r = op * filterProj C r := by
  constructor
  · intro h
    refine PauliFrame.matrix_eq_of_forall_mulVec fun φ => ?_
    simp only [← Matrix.mulVec_mulVec]
    exact filterProj_mulVec_eq_self_iff.mpr (h _ (filterProj_mulVec_mem C r φ))
  · intro h ψ hψ
    have h1 : op *ᵥ ψ = (filterProj C s * op * filterProj C r) *ᵥ ψ := by
      rw [h, ← Matrix.mulVec_mulVec, filterProj_mulVec_eq_self_iff.mpr hψ]
    rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact filterProj_mulVec_mem C s _

theorem MapsFilter.mono {op : Matrix (∀ i, X i) (∀ i, X i) ℂ} {r' s' : ℕ}
    (h : MapsFilter C r s op) (hr : r' ≤ r) (hs : s ≤ s') : MapsFilter C r' s' op :=
  fun ψ hψ => filterSpace_mono C hs (h ψ (filterSpace_mono C hr hψ))

theorem MapsFilter.comp {op₁ op₂ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {r₃ : ℕ}
    (h₁ : MapsFilter C r s op₁) (h₂ : MapsFilter C s r₃ op₂) : MapsFilter C r r₃ (op₂ * op₁) :=
  fun ψ hψ => by
    rw [← Matrix.mulVec_mulVec]
    exact h₂ _ (h₁ ψ hψ)

/-- An error on `w` sites maps the `r`-filter space into the `(r + w)`-filter space. -/
theorem mapsFilter_of_mem_siteErrors {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators X w) : MapsFilter C r (r + w) E :=
  fun _ hψ => mulVec_mem_filterSpace_add hE hψ

/-- The operators mapping the `r`-filter space into the `s`-filter space, a subspace. -/
def mapsFilterSpace (C : QCode (∀ i, X i)) (r s : ℕ) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) where
  carrier := {op | MapsFilter C r s op}
  add_mem' ha hb ψ hψ := by
    rw [Matrix.add_mulVec]
    exact add_mem (ha ψ hψ) (hb ψ hψ)
  zero_mem' ψ _ := by
    rw [Matrix.zero_mulVec]
    exact zero_mem _
  smul_mem' c a ha ψ hψ := by
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (ha ψ hψ)

/-- The operators mapping every state into the `s`-filter space (the recovery property of
Definition 10.17, which has no input filter), a subspace. -/
def recoversSpace (C : QCode (∀ i, X i)) (s : ℕ) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) where
  carrier := {op | ∀ ψ, op *ᵥ ψ ∈ filterSpace C s}
  add_mem' ha hb ψ := by
    rw [Matrix.add_mulVec]
    exact add_mem (ha ψ) (hb ψ)
  zero_mem' ψ := by
    rw [Matrix.zero_mulVec]
    exact zero_mem _
  smul_mem' c a ha ψ := by
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (ha ψ)

end Filter

/-! ### Definition 10.8: the ideal decoder -/

section IdealDecoder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **Definition 10.8: an ideal decoder** for the code `C` correcting `t` errors, with logical
basis type `L` (Gottesman, p. 167): an encoder `enc` of `C` (fixing which codeword encodes which
logical state) and a quantum channel `dec` from the physical system to the logical system that
corrects every error on at most `t` sites of an encoded state and returns the logical state
(`IsQECCWith`, Definition 2.1). The Kraus index of `dec` is the syndrome information the decoder
extracts; the ideal decoder of Definition 10.8 discards it (`IdealDecoder.map_conj`). It exists
exactly when the code has distance at least `2 t + 1` (`IdealDecoder.nonempty_iff`). -/
structure IdealDecoder (C : QCode (∀ i, X i)) (t : ℕ) (L : Type) [Fintype L] [DecidableEq L] where
  /-- The encoder: the logical state of every codeword. -/
  enc : Encoder C L
  /-- The decoding channel. -/
  dec : KrausFamily (∀ i, X i) L
  /-- The decoder corrects every error on at most `t` sites. -/
  isQECCWith : IsQECCWith enc.toMatrix dec (ManyBody.weightAtMostOperators X t : Set (Matrix (∀ i,
      X i) _ ℂ))

namespace IdealDecoder

variable {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  (D : IdealDecoder C t L)

/-- The ideal decoder is a quantum channel (trace preserving). -/
theorem isTP : D.dec.IsTP :=
  D.isQECCWith.isTP

/-- Every Kraus operator of the ideal decoder acts on a codeword with an error on at most `t`
sites as a scalar. -/
theorem exists_scalar {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ ManyBody.weightAtMostOperators
    X t)
    (j : D.dec.Index) : ∃ a : ℂ, D.dec.op j * E * D.enc.toMatrix = a • 1 :=
  D.isQECCWith.exists_scalar hE j

theorem exists_scalar_of_le {r : ℕ} (hr : r ≤ t) {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators X r) (j : D.dec.Index) :
    ∃ a : ℂ, D.dec.op j * E * D.enc.toMatrix = a • 1 :=
  D.exists_scalar (ManyBody.weightAtMostOperators_mono hr hE) j

/-- **Eq. (10.8):** the ideal decoder corrects an error on at most `t` sites of an encoded state
and returns the logical state, up to the factor that is the probability of the error. -/
theorem map_conj {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ ManyBody.weightAtMostOperators X t)
    :
    ∃ c : ℂ, ∀ ρ : Matrix L L ℂ,
      D.dec.map (E * D.enc.toMatrix * ρ * D.enc.toMatrixᴴ * Eᴴ) = c • ρ :=
  D.isQECCWith.map_conj hE

/-- On codewords the operators `Uᴴ E U` of errors on at most `t` sites are scalars (the errors
are detectable). -/
theorem exists_conjTranspose_enc_mul_mul_enc {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators X t) :
    ∃ c : ℂ, D.enc.toMatrixᴴ * E * D.enc.toMatrix = c • 1 :=
  exists_conjTranspose_mul_mul_eq_smul_one D.isTP
    (fun j => by simpa using D.exists_scalar (ManyBody.one_mem_weightAtMostOperators t) j)
        (D.exists_scalar hE)

/-- **The ideal decoder decodes:** on encoded states it returns the logical state exactly. -/
theorem map_encode [Nonempty L] (ρ : Matrix L L ℂ) :
    D.dec.map (D.enc.toMatrix * ρ * D.enc.toMatrixᴴ) = ρ := by
  obtain ⟨x₀⟩ := ‹Nonempty L›
  choose a ha using D.exists_scalar (ManyBody.one_mem_weightAtMostOperators t)
  have ha' : ∀ j, D.dec.op j * D.enc.toMatrix = a j • 1 := fun j => by simpa using ha j
  have h1 := D.dec.map_mul_mul_conjTranspose_eq_smul ha ρ
  rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at h1
  rw [h1]
  have h := D.isTP.conjTranspose_mul_mul_eq_sum 1 1 D.enc.toMatrix D.enc.toMatrix
  simp only [conjTranspose_one, Matrix.mul_one, D.enc.isometry, ha', conjTranspose_smul,
    Matrix.mul_smul, smul_smul] at h
  have h2 := congrFun (congrFun h x₀) x₀
  simp only [Matrix.one_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_one] at h2
  have h3 : (∑ j, a j * star (a j)) = 1 := by
    rw [h2]
  rw [h3, one_smul]

/-- **Existence of the ideal decoder** (Definition 10.8 with Corollary 2.8 and Theorem 2.7): for
an encoder of a nonzero code, a decoding channel correcting every error on at most `t` sites
exists exactly when the code has distance at least `2 t + 1`. -/
theorem exists_isQECCWith_iff [Nonempty L] (U : Encoder C L) :
    (∃ dec : KrausFamily (∀ i, X i) L,
        IsQECCWith U.toMatrix dec (ManyBody.weightAtMostOperators X t : Set (Matrix (∀ i, X i) _
            ℂ))) ↔
      DistGE C (2 * t + 1) := by
  rw [distGE_iff_corrects_siteErrors, ← U.isQECC_iff]
  rfl

/-- An ideal decoder exists for every encoder of a code of distance at least `2 t + 1`. -/
theorem nonempty_of_distGE [Nonempty L] (U : Encoder C L) (hd : DistGE C (2 * t + 1)) :
    Nonempty (IdealDecoder C t L) :=
  let ⟨dec, h⟩ := (exists_isQECCWith_iff U).mpr hd
  ⟨⟨U, dec, h⟩⟩

/-- A code with an ideal decoder for `t` errors has distance at least `2 t + 1`. -/
theorem distGE [Nonempty L] (D : IdealDecoder C t L) : DistGE C (2 * t + 1) :=
  (exists_isQECCWith_iff D.enc).mp ⟨D.dec, D.isQECCWith⟩

/-- An ideal decoder for `t` errors exists exactly when the code has distance at least
`2 t + 1` (for a code with an encoder of a nonempty logical system). -/
theorem nonempty_iff [Nonempty L] (U : Encoder C L) :
    Nonempty (IdealDecoder C t L) ↔ DistGE C (2 * t + 1) :=
  ⟨fun ⟨D⟩ => D.distGE, nonempty_of_distGE U⟩

end IdealDecoder

/-! ### Definitions 10.10–10.18 for an arbitrary code -/

namespace IdealDecoder

variable {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  (D : IdealDecoder C t L)

/-- **Ideal-decoder correctness on the `r`-filtered states** (the pictures (10.13) and (10.24)):
after the ideal decoder, the operator `op` acts on the states passing the `r`-filter as the
logical operator `U` after the ideal decoder (`DecodeCorrectWith`). -/
def DecodeCorrect (r : ℕ) (U : Matrix L L ℂ) (op : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Prop :=
  DecodeCorrectWith D.dec (filterProj C r) D.dec U op

/-- **Definitions 10.10 and 10.11: a fault-tolerant gate gadget branch** for an arbitrary code
(Gottesman, pp. 167–168). The operator `op` is a Kraus branch of a single-block gate gadget with
`s` faults implementing the logical gate `U`. Whenever `r + s ≤ t`:
* **GPP**, eq. (10.11): it maps the `r`-filter space into the `(r + s)`-filter space;
* **GCP**, eq. (10.13): after the ideal decoder it acts on `r`-filtered states as `U` after the
  ideal decoder. -/
structure IsFTGate (U : Matrix L L ℂ) (op : Matrix (∀ i, X i) (∀ i, X i) ℂ) (s : ℕ) : Prop where
  /-- FT Gate Error Propagation Property. -/
  gpp : ∀ r, r + s ≤ t → MapsFilter C r (r + s) op
  /-- FT Gate Correctness Property. -/
  gcp : ∀ r, r + s ≤ t → D.DecodeCorrect r U op

/-- **Definitions 10.13 and 10.14: a fault-tolerant preparation gadget branch** for an arbitrary
code (Gottesman, p. 169). The vector `ψ` is the output of a Kraus branch of a preparation gadget
with `s` faults for the logical state `v`. Whenever `s ≤ t`:
* **PPP**, eq. (10.19): `ψ` passes the `s`-filter;
* **PCP**, eq. (10.20): every Kraus branch of the ideal decoder returns a multiple of `v`. -/
structure IsFTPrep (v : L → ℂ) (ψ : (∀ i, X i) → ℂ) (s : ℕ) : Prop where
  /-- FT Preparation Error Propagation Property. -/
  ppp : s ≤ t → ψ ∈ filterSpace C s
  /-- FT Preparation Correctness Property. -/
  pcp : s ≤ t → ∀ k, ∃ c : ℂ, D.dec.op k *ᵥ ψ = c • v

/-- **Measurement correctness for one Kraus branch** (eq. (10.21) as an operator condition, as in
`Gadget.MeasCorrect`). The operator `K` is a Kraus branch of a measurement gadget reporting some
outcome, and `Pl` is the projector of the ideal measurement of the decoded logical state onto that
outcome. The branch is correct on the `r`-filtered states if it vanishes on every such state
whose ideally decoded logical states, on every branch of the ideal decoder, are annihilated by
`Pl`: the gadget reports an outcome only when the ideal measurement of the decoded state can give
it. -/
def MeasCorrect (r : ℕ) (Pl : Matrix L L ℂ) {O : Type*} (K : Matrix O (∀ i, X i) ℂ) : Prop :=
  ∀ ψ ∈ filterSpace C r, (∀ k, Pl *ᵥ (D.dec.op k *ᵥ ψ) = 0) → K *ᵥ ψ = 0

/-- **Definition 10.15: the MCP for a Kraus branch** of a measurement gadget with `s` faults
(Gottesman, p. 169): it is measurement-correct on the `r`-filtered states whenever `r + s ≤ t`. -/
def IsFTMeas (Pl : Matrix L L ℂ) {O : Type*} (K : Matrix O (∀ i, X i) ℂ) (s : ℕ) : Prop :=
  ∀ r, r + s ≤ t → D.MeasCorrect r Pl K

/-- **Definitions 10.16–10.18: a fault-tolerant error-correction gadget branch** for an arbitrary
code (Gottesman, p. 170). The operator `op` is a Kraus branch of an EC gadget with `s` faults.
* **ECRP**, eq. (10.23): if `s ≤ t`, `op` maps every state, with no input filter, into the
  `s`-filter space;
* **ECCP**, eq. (10.24): if `r + s ≤ t`, after the ideal decoder `op` acts on the `r`-filtered
  states as the logical identity. -/
structure IsFTEC (op : Matrix (∀ i, X i) (∀ i, X i) ℂ) (s : ℕ) : Prop where
  /-- FT Error Correction Recovery Property. -/
  ecrp : s ≤ t → op ∈ recoversSpace C s
  /-- FT Error Correction Correctness Property. -/
  eccp : ∀ r, r + s ≤ t → D.DecodeCorrect r 1 op

/-! #### The properties are subspaces (Theorem 10.1) -/

/-- The gate branches with `s` faults satisfying GPP and GCP for `U`, a subspace. -/
noncomputable def ftGateSpace (U : Matrix L L ℂ) (s : ℕ) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  ⨅ (r : ℕ) (_ : r + s ≤ t), mapsFilterSpace C r (r + s) ⊓ decodeCorrectSpace D.dec
    (filterProj C r) D.dec U

theorem mem_ftGateSpace {U : Matrix L L ℂ} {s : ℕ} {op : Matrix (∀ i, X i) (∀ i, X i) ℂ} :
    op ∈ D.ftGateSpace U s ↔ D.IsFTGate U op s := by
  simp only [ftGateSpace, Submodule.mem_iInf, Submodule.mem_inf]
  exact ⟨fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩,
    fun h r hr => ⟨h.gpp r hr, h.gcp r hr⟩⟩

/-- The prepared vectors with `s` faults satisfying PCP for `v`, a subspace. -/
def pcpSpace (v : L → ℂ) : Submodule ℂ ((∀ i, X i) → ℂ) where
  carrier := {ψ | ∀ k, ∃ c : ℂ, D.dec.op k *ᵥ ψ = c • v}
  add_mem' {a b} ha hb k := by
    obtain ⟨c, hc⟩ := ha k
    obtain ⟨d, hd⟩ := hb k
    exact ⟨c + d, by rw [Matrix.mulVec_add, hc, hd, add_smul]⟩
  zero_mem' k := ⟨0, by rw [Matrix.mulVec_zero, zero_smul]⟩
  smul_mem' c a ha k := by
    obtain ⟨d, hd⟩ := ha k
    exact ⟨c * d, by rw [Matrix.mulVec_smul, hd, smul_smul]⟩

/-- The prepared vectors with `s` faults satisfying PPP and PCP for `v`, a subspace. -/
noncomputable def ftPrepSpace (v : L → ℂ) (s : ℕ) : Submodule ℂ ((∀ i, X i) → ℂ) :=
  if s ≤ t then filterSpace C s ⊓ D.pcpSpace v else ⊤

theorem mem_ftPrepSpace {v : L → ℂ} {s : ℕ} {ψ : (∀ i, X i) → ℂ} :
    ψ ∈ D.ftPrepSpace v s ↔ D.IsFTPrep v ψ s := by
  rw [ftPrepSpace]
  split_ifs with hs
  · rw [Submodule.mem_inf]
    exact ⟨fun h => ⟨fun _ => h.1, fun _ => h.2⟩, fun h => ⟨h.ppp hs, h.pcp hs⟩⟩
  · exact ⟨fun _ => ⟨fun h => absurd h hs, fun h => absurd h hs⟩, fun _ => Submodule.mem_top⟩

/-- The measurement branches satisfying the MCP with `s` faults, a subspace. -/
def ftMeasSpace (O : Type*) (Pl : Matrix L L ℂ) (s : ℕ) :
    Submodule ℂ (Matrix O (∀ i, X i) ℂ) where
  carrier := {K | D.IsFTMeas Pl K s}
  add_mem' ha hb r hr ψ hψ h := by
    rw [Matrix.add_mulVec, ha r hr ψ hψ h, hb r hr ψ hψ h, add_zero]
  zero_mem' _ _ ψ _ _ := Matrix.zero_mulVec ψ
  smul_mem' c a ha r hr ψ hψ h := by
    rw [Matrix.smul_mulVec, ha r hr ψ hψ h, smul_zero]

/-- The EC branches with `s` faults satisfying ECRP and ECCP, a subspace. -/
noncomputable def ftECSpace (s : ℕ) : Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  (if s ≤ t then recoversSpace C s else ⊤) ⊓
    ⨅ (r : ℕ) (_ : r + s ≤ t), decodeCorrectSpace D.dec (filterProj C r) D.dec 1

theorem mem_ftECSpace {s : ℕ} {op : Matrix (∀ i, X i) (∀ i, X i) ℂ} :
    op ∈ D.ftECSpace s ↔ D.IsFTEC op s := by
  rw [ftECSpace, Submodule.mem_inf]
  simp only [Submodule.mem_iInf]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun hs => ?_, h₂⟩
    simpa only [hs, ↓reduceIte] using h₁
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, h₂⟩
    split_ifs with hs
    · exact h₁ hs
    · exact Submodule.mem_top

/-! #### Composition and ideal gadgets -/

/-- **Composition of fault-tolerant gate gadgets** (the step of Proposition 11.2 for an arbitrary
code): a branch with `s₁` faults for `U₁` followed by a branch with `s₂` faults for `U₂` is a
branch with `s₁ + s₂` faults for `U₂ * U₁`. -/
theorem IsFTGate.comp {U₁ U₂ : Matrix L L ℂ} {op₁ op₂ : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {s₁ s₂ : ℕ} (h₁ : D.IsFTGate U₁ op₁ s₁) (h₂ : D.IsFTGate U₂ op₂ s₂) :
    D.IsFTGate (U₂ * U₁) (op₂ * op₁) (s₁ + s₂) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h := (h₁.gpp r (by omega)).comp (h₂.gpp (r + s₁) (by omega))
    rwa [Nat.add_assoc] at h
  · exact DecodeCorrectWith.comp (h₁.gcp r (by omega))
      (mapsFilter_iff_filterProj.mp (h₁.gpp r (by omega))) (h₂.gcp (r + s₁) (by omega))

/-- The scalars `Uᴴ E U` for the ideal decoder applied to corrupted codewords: an operator that
is a logical operator conjugated by the encoder satisfies the hypothesis of
`decodeCorrectWith_of_forall`. -/
theorem decodeCorrect_of_forall [Nonempty L] {r : ℕ} (hr : r ≤ t) {U : Matrix L L ℂ}
    {op : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (h : ∀ E ∈ ManyBody.weightAtMostOperators X r, ∀ k, ∃ a : ℂ, D.dec.op k * op * E *
        D.enc.toMatrix = a • U) :
    D.DecodeCorrect r U op :=
  decodeCorrectWith_of_forall D.isTP (fun _ hE j => D.exists_scalar_of_le hr hE j)
    (fun v => filterSpace_eq_errorRange D.enc r ▸ filterProj_mulVec_mem C r v) h

/-- **The ideal logical gate is fault tolerant:** for every logical operator `U`, the operator
`enc U encᴴ` (decode by the encoder adjoint, apply `U`, re-encode) satisfies GPP and GCP with no
faults. -/
theorem isFTGate_encode [Nonempty L] (U : Matrix L L ℂ) :
    D.IsFTGate U (D.enc.toMatrix * U * D.enc.toMatrixᴴ) 0 := by
  refine ⟨fun r _ ψ _ => ?_, fun r hr => D.decodeCorrect_of_forall (by omega) fun E hE k => ?_⟩
  · simp only [← Matrix.mulVec_mulVec]
    exact le_filterSpace C _ (D.enc.mulVec_mem _)
  · choose a ha using D.exists_scalar (ManyBody.one_mem_weightAtMostOperators t)
    obtain ⟨c, hc⟩ := D.exists_conjTranspose_enc_mul_mul_enc
      (ManyBody.weightAtMostOperators_mono (by omega : r ≤ t) hE)
    refine ⟨a k * c, ?_⟩
    have ha' : D.dec.op k * D.enc.toMatrix = a k • 1 := by simpa using ha k
    calc D.dec.op k * (D.enc.toMatrix * U * D.enc.toMatrixᴴ) * E * D.enc.toMatrix
        = (D.dec.op k * D.enc.toMatrix) * U * (D.enc.toMatrixᴴ * E * D.enc.toMatrix) := by
          simp only [Matrix.mul_assoc]
      _ = (a k * c) • U := by
          rw [ha', hc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
            mul_comm]

/-- **Storage is fault tolerant:** the identity operator (a wait location on every qubit with no
fault) satisfies GPP and GCP for the logical identity. -/
theorem isFTGate_one : D.IsFTGate 1 1 0 := by
  classical
  refine ⟨fun r _ ψ hψ => by simpa using hψ,
    fun r _ => ⟨fun k j => if j = k then 1 else 0, fun k => ?_⟩⟩
  simp

/-- **The ideal preparation is fault tolerant:** the encoded state `enc v` satisfies PPP and PCP
with no faults. -/
theorem isFTPrep_encode (v : L → ℂ) : D.IsFTPrep v (D.enc.toMatrix *ᵥ v) 0 := by
  refine ⟨fun _ => ?_, fun _ k => ?_⟩
  · rw [filterSpace_zero]
    exact D.enc.mulVec_mem v
  · obtain ⟨a, ha⟩ := D.exists_scalar (ManyBody.one_mem_weightAtMostOperators t) k
    refine ⟨a, ?_⟩
    rw [Matrix.mulVec_mulVec, show D.dec.op k * D.enc.toMatrix = a • 1 by simpa using ha,
      Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **The ideal measurement is fault tolerant:** the Kraus branch `Pl * dec k` (decode ideally,
then measure) satisfies the MCP with no faults. -/
theorem isFTMeas_mul_dec (Pl : Matrix L L ℂ) (k : D.dec.Index) :
    D.IsFTMeas Pl (Pl * D.dec.op k) 0 := fun _ _ ψ _ h => by
  rw [← Matrix.mulVec_mulVec]
  exact h k

/-- **The ideal error correction is fault tolerant:** every Kraus branch `enc * dec k` of the
ideal recovery (decode ideally and re-encode) satisfies ECRP and ECCP with no faults. -/
theorem isFTEC_encode_mul_dec (k : D.dec.Index) :
    D.IsFTEC (D.enc.toMatrix * D.dec.op k) 0 := by
  classical
  refine ⟨fun _ ψ => ?_, fun r _ => ?_⟩
  · rw [filterSpace_zero, ← Matrix.mulVec_mulVec]
    exact D.enc.mulVec_mem _
  · choose a ha using D.exists_scalar (ManyBody.one_mem_weightAtMostOperators t)
    refine ⟨fun m j => if j = k then a m else 0, fun m => ?_⟩
    have ha' : D.dec.op m * D.enc.toMatrix = a m • 1 := by simpa using ha m
    rw [← Matrix.mul_assoc, ha']
    simp

end IdealDecoder

end IdealDecoder

/-! ### Corollary 10.2 for an arbitrary code on qubits -/

section Pauli

variable {Q Loc : Type} [Fintype Q] [DecidableEq Q] [Finite Loc] {C : QCode (Q → F2)} {t : ℕ}
  {L : Type} [Fintype L] [DecidableEq L] (D : IdealDecoder (X := fun _ : Q => F2) C t L)
  {Φ : Finset Loc}

/-- **Corollary 10.2 for the gate properties of an arbitrary qubit code** (Gottesman, p. 171): if
every Pauli branch of a gate gadget on the fault path `Φ` satisfies GPP and GCP, then so does the
gadget with arbitrary operators on the faulty locations. -/
theorem _root_.LocGadget.isFTGate_of_forall_pauli
    (G : LocGadget Q Loc (Matrix (Q → F2) (Q → F2) ℂ)) {U : Matrix L L ℂ} {s : ℕ}
    (h : ∀ Pf : Loc → Pauli Q, G.IsPauliFault Φ Pf → D.IsFTGate U (G.pauliBranch Pf) s)
    {N : Loc → Matrix (Q → F2) (Q → F2) ℂ} (hN : G.IsFaultFamily Φ N) :
    D.IsFTGate U (G.eval N) s :=
  D.mem_ftGateSpace.mp (G.mem_of_forall_pauli (fun Pf hPf => D.mem_ftGateSpace.mpr (h Pf hPf)) hN)

/-- **Corollary 10.2 for the EC properties of an arbitrary qubit code.** -/
theorem _root_.LocGadget.isFTEC_of_forall_pauli
    (G : LocGadget Q Loc (Matrix (Q → F2) (Q → F2) ℂ)) {s : ℕ}
    (h : ∀ Pf : Loc → Pauli Q, G.IsPauliFault Φ Pf → D.IsFTEC (G.pauliBranch Pf) s)
    {N : Loc → Matrix (Q → F2) (Q → F2) ℂ} (hN : G.IsFaultFamily Φ N) :
    D.IsFTEC (G.eval N) s :=
  D.mem_ftECSpace.mp (G.mem_of_forall_pauli (fun Pf hPf => D.mem_ftECSpace.mpr (h Pf hPf)) hN)

/-- **Corollary 10.2 for the preparation properties of an arbitrary qubit code.** -/
theorem _root_.LocGadget.isFTPrep_of_forall_pauli (G : LocGadget Q Loc ((Q → F2) → ℂ))
    {v : L → ℂ} {s : ℕ}
    (h : ∀ Pf : Loc → Pauli Q, G.IsPauliFault Φ Pf → D.IsFTPrep v (G.pauliBranch Pf) s)
    {N : Loc → Matrix (Q → F2) (Q → F2) ℂ} (hN : G.IsFaultFamily Φ N) :
    D.IsFTPrep v (G.eval N) s :=
  D.mem_ftPrepSpace.mp
    (G.mem_of_forall_pauli (fun Pf hPf => D.mem_ftPrepSpace.mpr (h Pf hPf)) hN)

/-- **Corollary 10.2 for the measurement property of an arbitrary qubit code.** -/
theorem _root_.LocGadget.isFTMeas_of_forall_pauli {O : Type}
    (G : LocGadget Q Loc (Matrix O (Q → F2) ℂ)) {Pl : Matrix L L ℂ} {s : ℕ}
    (h : ∀ Pf : Loc → Pauli Q, G.IsPauliFault Φ Pf → D.IsFTMeas Pl (G.pauliBranch Pf) s)
    {N : Loc → Matrix (Q → F2) (Q → F2) ℂ} (hN : G.IsFaultFamily Φ N) :
    D.IsFTMeas Pl (G.eval N) s :=
  (G.mem_of_forall_pauli (P := D.ftMeasSpace O Pl s) h hN :)

end Pauli

end QCode

/-! ### Stabilizer codes: the definitions of `FTQCLean.FT.Gadgets` are instances -/

section Stabilizer

open QCode

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **The `r`-filter of a stabilizer code is the `r`-filter of its code space** (Definition 10.7):
the span of the codewords acted on by Pauli operators of weight at most `r` is the span of the
codewords acted on by arbitrary errors on at most `r` qubits. -/
theorem StabCode.errorSpace_eq_filterSpace (S : StabCode ι) (r : ℕ) :
    S.errorSpace r = filterSpace (X := fun _ : ι => F2) S.codeSpace r := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    exact mulVec_mem_filterSpace (Pauli.toMatrix_mem_siteErrors hE) hψ
  · rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    have h0 : ψ ∈ S.errorSpace 0 := by
      simpa using StabCode.toMatrix_mulVec_mem_errorSpace (E := 1) (by simp) hψ
    simpa using Gadget.siteErrors_mulVec_mem_errorSpace_add hE h0

theorem StabCode.projMatrix_errorSpace_eq_filterProj (S : StabCode ι) (r : ℕ) :
    (S.errorSpace r).projMatrix = filterProj (X := fun _ : ι => F2) S.codeSpace r := by
  rw [S.errorSpace_eq_filterSpace]
  rfl

variable [Fintype κ] [DecidableEq κ]

/-- **The ideal decoder of a stabilizer code is an ideal decoder** (Definition 10.8): for a frame
with a correction table of least weight of a stabilizer code of distance at least `2 t + 1`, the
encoder of the frame and the syndrome-keeping decoder `decodeKraus` form an ideal decoder of the
code space for `t` errors. -/
noncomputable def StabCode.Frame.toIdealDecoder {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) :
    IdealDecoder (X := fun _ : ι => F2) S.codeSpace t (lam → F2) where
  enc := ⟨F.encoderMatrix z, F.conjTranspose_encoderMatrix_mul_self z, F.range_encoderMatrix z⟩
  dec := ⟨κ → F2, F.decodeKraus z⟩
  isQECCWith := isQECCWith_iff_forall_exists_scalar.mpr
    ⟨F.sum_conjTranspose_decodeKraus_mul_self z,
      fun _ hE j => Gadget.exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd hE j⟩

variable {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
  (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1))

@[simp]
theorem StabCode.Frame.toIdealDecoder_enc :
    (F.toIdealDecoder z hMin hd).enc.toMatrix = F.encoderMatrix z :=
  rfl

@[simp]
theorem StabCode.Frame.toIdealDecoder_dec_op (s : κ → F2) :
    (F.toIdealDecoder z hMin hd).dec.op s = F.decodeKraus z s :=
  rfl

/-- `Gadget.MapsErrorSpace` is `QCode.MapsFilter` for the code space. -/
theorem Gadget.mapsErrorSpace_iff_mapsFilter {r s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ} :
    Gadget.MapsErrorSpace S r s op ↔ MapsFilter (X := fun _ : ι => F2) S.codeSpace r s op := by
  simp only [Gadget.MapsErrorSpace, MapsFilter, StabCode.errorSpace_eq_filterSpace]

/-- **`Gadget.IdealDecodeCorrect` is ideal-decoder correctness for the stabilizer decoder**
(Definitions 10.11 and 10.18). The stabilizer form has no filter on the right; for a correction
table of least weight the filter after a syndrome branch of the decoder is the indicator of
`wt (dec s) ≤ r`, so the two agree. -/
theorem Gadget.idealDecodeCorrect_iff_decodeCorrect {r : ℕ} {U : Matrix (lam → F2) (lam → F2) ℂ}
    {op : Matrix (ι → F2) (ι → F2) ℂ} :
    Gadget.IdealDecodeCorrect F z r U op ↔ (F.toIdealDecoder z hMin hd).DecodeCorrect r U op := by
  change (∃ A : Matrix (κ → F2) (κ → F2) ℂ, ∀ s_out,
      F.decodeKraus z s_out * op * (S.errorSpace r).projMatrix =
        ∑ s_in, A s_out s_in • (U * F.decodeKraus z s_in)) ↔
    ∃ A : Matrix (κ → F2) (κ → F2) ℂ, ∀ s_out,
      F.decodeKraus z s_out * op * filterProj (X := fun _ : ι => F2) S.codeSpace r =
        ∑ s_in, A s_out s_in • (U * F.decodeKraus z s_in *
          filterProj (X := fun _ : ι => F2) S.codeSpace r)
  rw [← S.projMatrix_errorSpace_eq_filterProj]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, fun s_out => ?_⟩
    conv_lhs => rw [← Submodule.projMatrix_mul_self, ← Matrix.mul_assoc, hA, Matrix.sum_mul]
    simp only [Matrix.smul_mul]
  · rintro ⟨A, hA⟩
    refine ⟨fun s_out s_in => A s_out s_in * if (F.dec s_in).weight ≤ r then 1 else 0,
      fun s_out => ?_⟩
    rw [hA]
    refine Finset.sum_congr rfl fun s_in _ => ?_
    rw [Matrix.mul_assoc, Gadget.decodeKraus_mul_projMatrix F z hMin, Matrix.mul_smul, smul_smul]

/-- **`Gadget.IsGa` is `QCode.IdealDecoder.IsFTGate`** (Definitions 10.10 and 10.11). -/
theorem Gadget.isGa_iff_isFTGate {U : Matrix (lam → F2) (lam → F2) ℂ}
    {op : Matrix (ι → F2) (ι → F2) ℂ} {s : ℕ} :
    Gadget.IsGa F z t U op s ↔ (F.toIdealDecoder z hMin hd).IsFTGate U op s :=
  ⟨fun h => ⟨fun r hr => Gadget.mapsErrorSpace_iff_mapsFilter.mp (h.prop r hr),
      fun r hr => (Gadget.idealDecodeCorrect_iff_decodeCorrect F z hMin hd).mp (h.correct r hr)⟩,
    fun h => ⟨fun r hr => Gadget.mapsErrorSpace_iff_mapsFilter.mpr (h.gpp r hr),
      fun r hr => (Gadget.idealDecodeCorrect_iff_decodeCorrect F z hMin hd).mpr (h.gcp r hr)⟩⟩

/-- **`Gadget.IsFTECH` is `QCode.IdealDecoder.IsFTEC`** (Definitions 10.17 and 10.18). -/
theorem Gadget.isFTECH_iff_isFTEC {op : Matrix (ι → F2) (ι → F2) ℂ} {s : ℕ} :
    Gadget.IsFTECH F z t op s ↔ (F.toIdealDecoder z hMin hd).IsFTEC op s := by
  have hrec : op ∈ Gadget.recoverySpace S s ↔
      op ∈ recoversSpace (X := fun _ : ι => F2) S.codeSpace s := by
    change (∀ ψ, op *ᵥ ψ ∈ S.errorSpace s) ↔
      ∀ ψ, op *ᵥ ψ ∈ filterSpace (X := fun _ : ι => F2) S.codeSpace s
    rw [StabCode.errorSpace_eq_filterSpace]
  exact ⟨fun h => ⟨fun hs => hrec.mp (h.ecrp hs),
      fun r hr => (Gadget.idealDecodeCorrect_iff_decodeCorrect F z hMin hd).mp (h.eccp r hr)⟩,
    fun h => ⟨fun hs => hrec.mpr (h.ecrp hs),
      fun r hr => (Gadget.idealDecodeCorrect_iff_decodeCorrect F z hMin hd).mpr (h.eccp r hr)⟩⟩

/-- **`Gadget.IsPrep` is `QCode.IdealDecoder.IsFTPrep`** (Definitions 10.13 and 10.14). -/
theorem Gadget.isPrep_iff_isFTPrep {v : (lam → F2) → ℂ} {ψ : (ι → F2) → ℂ} {s : ℕ} :
    Gadget.IsPrep F z t v ψ s ↔ (F.toIdealDecoder z hMin hd).IsFTPrep v ψ s := by
  have hs : ∀ s, S.errorSpace s = filterSpace (X := fun _ : ι => F2) S.codeSpace s :=
    S.errorSpace_eq_filterSpace
  exact ⟨fun h => ⟨fun h' => hs s ▸ h.ppp h', h.pcp⟩,
    fun h => ⟨fun h' => (hs s).symm ▸ h.ppp h', h.pcp⟩⟩

omit [Fintype κ] [DecidableEq κ] in
/-- For a projector `Pm` (Hermitian and idempotent), `Pm` annihilates a codeword exactly when the
logical operator `encᴴ Pm enc` annihilates its logical state. -/
theorem StabCode.Frame.projector_mulVec_encoderMatrix_eq_zero_iff {Pm : Matrix (ι → F2) (ι → F2) ℂ}
    (hPh : Pm.IsHermitian) (hPP : Pm * Pm = Pm) (y : (lam → F2) → ℂ) :
    Pm *ᵥ (F.encoderMatrix z *ᵥ y) = 0 ↔
      ((F.encoderMatrix z)ᴴ * Pm * F.encoderMatrix z) *ᵥ y = 0 := by
  constructor
  · intro h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · intro h
    set w := Pm *ᵥ (F.encoderMatrix z *ᵥ y)
    have hw : star w ⬝ᵥ w = star y ⬝ᵥ (((F.encoderMatrix z)ᴴ * Pm * F.encoderMatrix z) *ᵥ y) := by
      rw [star_mulVec_dotProduct_mulVec, hPh.eq, hPP, Matrix.mulVec_mulVec,
        star_mulVec_dotProduct_mulVec, Matrix.mul_assoc]
    rw [h, dotProduct_zero] at hw
    exact star_dotProduct_self_eq_zero.mp hw

/-- **`Gadget.MeasCorrect` is `QCode.IdealDecoder.MeasCorrect`** (Definition 10.15). For a
projector `Pm` of the ideal measurement on the physical codewords, the stabilizer form (the
ideally corrected codewords are annihilated by `Pm`) is the general form for the projector
`encᴴ Pm enc` on the logical states. -/
theorem Gadget.measCorrect_iff {O : Type*} {Pm : Matrix (ι → F2) (ι → F2) ℂ} (hPh : Pm.IsHermitian)
    (hPP : Pm * Pm = Pm) {r : ℕ} {K : Matrix O (ι → F2) ℂ} :
    Gadget.MeasCorrect F z r Pm K ↔
      (F.toIdealDecoder z hMin hd).MeasCorrect r
        ((F.encoderMatrix z)ᴴ * Pm * F.encoderMatrix z) K := by
  simp only [Gadget.MeasCorrect, IdealDecoder.MeasCorrect, ← StabCode.errorSpace_eq_filterSpace,
    F.projector_mulVec_encoderMatrix_eq_zero_iff z hPh hPP]
  exact Iff.rfl

/-- **`Gadget.IsMCPH` is `QCode.IdealDecoder.IsFTMeas`** (Definition 10.15). -/
theorem Gadget.isMCPH_iff_isFTMeas {O : Type*} {Pm : Matrix (ι → F2) (ι → F2) ℂ}
    (hPh : Pm.IsHermitian) (hPP : Pm * Pm = Pm) {K : Matrix O (ι → F2) ℂ} {s : ℕ} :
    Gadget.IsMCPH F z t Pm K s ↔
      (F.toIdealDecoder z hMin hd).IsFTMeas ((F.encoderMatrix z)ᴴ * Pm * F.encoderMatrix z) K s :=
  forall₂_congr fun _ _ => Gadget.measCorrect_iff F z hMin hd hPh hPP

end Stabilizer
