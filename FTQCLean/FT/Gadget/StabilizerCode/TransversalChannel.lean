/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.StabilizerCode.GadgetChannels

/-!
# Proposition 11.1 for transversal quantum operations

Definition 11.1 calls a quantum operation `ℱ` on `m` blocks transversal when `ℱ = ⨂ i, 𝒢_i`,
`𝒢_i` acting on the `i`-th sites of all blocks; the book stresses that `ℱ` need not be unitary.
`QCode.IdealDecoder.transversal_isFTBlockGate` proves Proposition 11.1 for unitary factors. This
file proves it for arbitrary quantum operations `𝒢_i`, given by trace-preserving Kraus families
`K i`.

The book handles a non-unitary `ℱ` by purification. Here the purification is replaced by the
completeness relation `∑ c, (K i c)† (K i c) = 1`: on a site `i` that carries an input error `E_i`
or a fault `N_i`,
`N_i E_i = ∑ c, (N_i E_i (K i c)†) (K i c)`,
so a faulty Kraus branch after a product error is a sum of transversal errors on the same sites
followed by Kraus operators `⨂ i, K i (b i)` of the ideal gadget. Those map codewords to
codewords and act on them as a multiple of the logical gate, and the proof of the unitary case
goes through.

The book reads "`ℱ` is a gate gadget for `U`" as "`ℱ` maps codewords correctly to codewords"
(p. 179): every encoded state goes to a state on the code space, and `D ∘ ℱ ∘ E = U`
(Definition 10.4, eq. (10.5)). By the freedom of Kraus operators this says that every Kraus
operator of `ℱ` acts on the encoded blocks as a multiple of `U`
(`QCode.IdealDecoder.exists_op_mul_blockEnc_eq_smul_of_isGadgetFor`). A Kraus branch of the
faulty gadget with fault path `Φ` is `⨂ i, N i` with `N i = K i (a i)` off `Φ` and `N i`
arbitrary on `Φ`, an arbitrary Kraus operator of the channel of a faulty location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 11.1, Proposition 11.1 and its proof (eqs. (11.1)–(11.7)),
Definition 10.4.

## Main statements

* `QCode.transversalOp_mul_eq_sum`: the decomposition of a faulty branch after an error.
* `QCode.transversalKraus_mapsBlockFilter`: the GPP of a transversal quantum operation.
* `QCode.IdealDecoder.transversalKraus_isFTBlockGate`: Proposition 11.1 for transversal quantum
  operations whose Kraus operators act on the encoded blocks as multiples of the gate.
* `QCode.IdealDecoder.transversalKraus_isFTBlockGate_of_isGadgetFor`: **Proposition 11.1** for
  transversal quantum operations, with the gadget hypothesis as the book reads it.
-/

open Matrix

namespace QCode

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The transversal quantum operation `⨂ i, 𝒢_i` on the blocks `B` (Definition 11.1), where `𝒢_i`
has the Kraus family `K i` and acts on the `i`-th sites of all blocks: its Kraus operators are
`⨂ i, K i (b i)`. -/
noncomputable def transversalKraus (K : ∀ i, KrausFamily (B → X i) (B → X i)) :
    KrausFamily (B → ∀ i, X i) (B → ∀ i, X i) where
  Index := ∀ i, (K i).Index
  op b := transversalOp fun i => (K i).op (b i)

open Classical in
/-- The transversal error in front of the Kraus operator `⨂ i, K i (b i)` in the decomposition
of the branch `⨂ i, N i E_i`: `N i E_i (K i (b i))†` on the sites of `T`, and off `T` the identity
if `b i = a i` and `0` otherwise. -/
noncomputable def frontFactor (K : ∀ i, KrausFamily (B → X i) (B → X i)) (T : Finset ι)
    (a : ∀ i, (K i).Index) (M : ∀ i, Matrix (B → X i) (B → X i) ℂ) (b : ∀ i, (K i).Index)
    (i : ι) : Matrix (B → X i) (B → X i) ℂ :=
  if i ∈ T then M i * ((K i).op (b i))ᴴ else if b i = a i then 1 else 0

/-- **Purification by completeness.** If `M i = K i (a i)` off the finite set of sites `T`, the
transversal operator `⨂ i, M i` is the sum over the Kraus indices `b` of the transversal errors
`⨂ i, frontFactor … b i`, which act on at most the sites of `T`, followed by the Kraus operators
`⨂ i, K i (b i)` of the transversal operation. -/
theorem transversalOp_mul_eq_sum {K : ∀ i, KrausFamily (B → X i) (B → X i)}
    (hK : ∀ i, (K i).IsTP) {T : Finset ι} {a : ∀ i, (K i).Index}
    {M : ∀ i, Matrix (B → X i) (B → X i) ℂ} (hM : ∀ i ∉ T, M i = (K i).op (a i)) :
    transversalOp M = ∑ b : ∀ i, (K i).Index,
      transversalOp (frontFactor K T a M b) * transversalOp fun i => (K i).op (b i) := by
  classical
  have hsite : M = fun i => ∑ c, (if i ∈ T then M i * ((K i).op c)ᴴ
      else if c = a i then 1 else 0) * (K i).op c := by
    funext i
    by_cases hi : i ∈ T
    · have h1 : ∑ c, ((K i).op c)ᴴ * (K i).op c = 1 := hK i
      simp only [hi, ↓reduceIte, Matrix.mul_assoc, ← Finset.mul_sum, h1, Matrix.mul_one]
    · simp [hi, ite_mul, hM i hi]
  conv_lhs => rw [hsite]
  rw [← transversalOpML_apply, MultilinearMap.map_sum (transversalOpML B X)
    (fun i c => (if i ∈ T then M i * ((K i).op c)ᴴ else if c = a i then 1 else 0) * (K i).op c)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [transversalOpML_apply, transversalOp_mul]
  rfl

/-- The front factors are transversal errors on at most `|T|` sites of every block. -/
theorem transversalOp_frontFactor_mem_blockErrors (K : ∀ i, KrausFamily (B → X i) (B → X i))
    (T : Finset ι) (a : ∀ i, (K i).Index) (M : ∀ i, Matrix (B → X i) (B → X i) ℂ)
    (b : ∀ i, (K i).Index) :
    transversalOp (frontFactor K T a M b) ∈ blockErrors X (fun _ : B => T.card) := by
  classical
  by_cases h : ∀ i ∉ T, b i = a i
  · exact transversalOp_mem_blockErrors fun i hi => by simp [frontFactor, hi, h i hi]
  · push Not at h
    obtain ⟨i, hi, hb⟩ := h
    rw [← transversalOpML_apply,
      (transversalOpML B X).map_coord_zero i (by simp [frontFactor, hi, hb])]
    exact Submodule.zero_mem _

/-- **Proposition 11.1, GPP, for a transversal quantum operation** (Gottesman, pp. 179–181). Let
`⨂ i, 𝒢_i` be a transversal operation whose Kraus operators `⨂ i, K i (b i)` map the codewords of
`C` on the blocks `B` to codewords, and let a Kraus branch of the faulty gadget be `⨂ i, N i` with
`N i = K i (a i)` off the fault path `Φ`. After the filters `r a` on the input blocks, every output
block passes the filter `∑ a, r a + |Φ|`. -/
theorem transversalKraus_mapsBlockFilter {K : ∀ i, KrausFamily (B → X i) (B → X i)}
    (hK : ∀ i, (K i).IsTP) {C : QCode (∀ i, X i)}
    (hcode : ∀ b : ∀ i, (K i).Index, ∀ Ψ ∈ tensorCode C B,
      transversalOp (fun i => (K i).op (b i)) *ᵥ Ψ ∈ tensorCode C B)
    {Φ : Finset ι} {a : ∀ i, (K i).Index} {N : ∀ i, Matrix (B → X i) (B → X i) ℂ}
    (hN : ∀ i ∉ Φ, N i = (K i).op (a i)) (r : B → ℕ) :
    MapsBlockFilter C r (fun _ => ∑ a, r a + Φ.card) (transversalOp N) := by
  obtain ⟨U⟩ := nonempty_encoder C
  set Ub := blockEnc U B
  have key : blockErrors X r ≤ preimageSpace (transversalOp N) Ub
      (errorRange Ub (blockErrors X fun _ => ∑ a, r a + Φ.card)) := by
    refine blockErrors_le_of_forall fun S hS e he x => ?_
    set T := Φ ∪ Finset.univ.biUnion S
    have hM : ∀ i ∉ T, N i * (Matrix.piKron (fun a => e a i) : Matrix (B → X i) (B → X i) ℂ) =
        (K i).op (a i) := by
      intro i hi
      simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
        not_exists] at hi
      rw [hN i hi.1, show (fun a => e a i) = fun _ => (1 : Matrix (X i) (X i) ℂ) from
        funext fun a => he a i (hi.2 a), Matrix.piKron_one, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, piKron_piKron_eq_transversalOp, transversalOp_mul,
      transversalOp_mul_eq_sum hK hM, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨y, hy⟩ : transversalOp (fun i => (K i).op (b i)) *ᵥ (Ub *ᵥ x) ∈
        LinearMap.range Ub.mulVecLin := by
      rw [← tensorCode_eq_range U]
      exact hcode b _ (blockEnc_mulVec_mem_tensorCode U x)
    rw [← hy, Matrix.mulVecLin_apply]
    exact errorRange_mono (blockErrors_mono fun _ => card_union_biUnion_le hS)
      (mulVec_mem_errorRange (transversalOp_frontFactor_mem_blockErrors K T a _ b) y)
  intro Ψ hΨ
  rw [blockFilterSpace_eq_errorRange U] at hΨ ⊢
  induction hΨ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨E, hE, x, rfl⟩ := hφ
    exact key hE x
  | zero => simp
  | add v w _ _ hv hw =>
    rw [Matrix.mulVec_add]
    exact add_mem hv hw
  | smul c v _ hv =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c hv

namespace IdealDecoder

variable {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  (D : IdealDecoder C t L)

/-- **Proposition 11.1, GCP, for a transversal quantum operation** (Gottesman, pp. 180–181,
eqs. (11.4)–(11.7)). Let `⨂ i, 𝒢_i` be a transversal operation each of whose Kraus operators
`⨂ i, K i (b i)` acts on the encoded blocks as a multiple of the logical gate `U`, and let a
Kraus branch of the faulty gadget be `⨂ i, N i` with `N i = K i (a i)` off the fault path `Φ`. If
`∑ a, r a + |Φ| ≤ t`, then after the ideal decoders on all blocks the branch acts on the states
passing the filters `r a` as `U` after the ideal decoders. -/
theorem transversalKraus_blockDecodeCorrect [Nonempty L]
    {K : ∀ i, KrausFamily (B → X i) (B → X i)} (hK : ∀ i, (K i).IsTP)
    {U : Matrix (B → L) (B → L) ℂ}
    (hU : ∀ b : ∀ i, (K i).Index, ∃ c : ℂ,
      transversalOp (fun i => (K i).op (b i)) * blockEnc D.enc B = c • (blockEnc D.enc B * U))
    {Φ : Finset ι} {a : ∀ i, (K i).Index} {N : ∀ i, Matrix (B → X i) (B → X i) ℂ}
    (hN : ∀ i ∉ Φ, N i = (K i).op (a i)) {r : B → ℕ} (hr : ∑ a, r a + Φ.card ≤ t) :
    D.BlockDecodeCorrect r U (transversalOp N) := by
  have hra : ∀ a, r a ≤ t := fun a =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (by omega)
  choose c hc using hU
  refine D.blockDecodeCorrect_of_forall hra fun E hE k => ?_
  let P : Submodule ℂ (Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) :=
    { carrier := {M | ∃ z : ℂ, (D.blockDec B).op k * transversalOp N * M * blockEnc D.enc B =
        z • U}
      add_mem' := by
        rintro M M' ⟨z, hz⟩ ⟨z', hz'⟩
        exact ⟨z + z', by rw [Matrix.mul_add, Matrix.add_mul, hz, hz', add_smul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro w M ⟨z, hz⟩
        exact ⟨w * z, by rw [Matrix.mul_smul, Matrix.smul_mul, hz, smul_smul]⟩ }
  refine (blockErrors_le_of_forall (P := P) fun S hS e he => ?_) hE
  set T := Φ ∪ Finset.univ.biUnion S
  have hM : ∀ i ∉ T, N i * (Matrix.piKron (fun a => e a i) : Matrix (B → X i) (B → X i) ℂ) =
      (K i).op (a i) := by
    intro i hi
    simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists] at hi
    rw [hN i hi.1, show (fun a => e a i) = fun _ => (1 : Matrix (X i) (X i) ℂ) from
      funext fun a => he a i (hi.2 a), Matrix.piKron_one, Matrix.mul_one]
  have hT : T.card ≤ t := (card_union_biUnion_le hS).trans hr
  choose d hd using fun b : ∀ i, (K i).Index => D.blockDec_exists_scalar (fun _ => hT)
    (transversalOp_frontFactor_mem_blockErrors K T a
      (fun i => N i * (Matrix.piKron (fun a => e a i) : Matrix (B → X i) (B → X i) ℂ)) b) k
  refine ⟨∑ b, c b * d b, ?_⟩
  change (D.blockDec B).op k * transversalOp N * Matrix.piKron (fun a => Matrix.piKron (e a)) *
    blockEnc D.enc B = _
  rw [Matrix.mul_assoc ((D.blockDec B).op k), piKron_piKron_eq_transversalOp, transversalOp_mul,
    transversalOp_mul_eq_sum hK hM, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (transversalOp _) (blockEnc D.enc B), hc b,
    Matrix.mul_smul, ← Matrix.mul_assoc, hd b, Matrix.smul_mul, Matrix.one_mul, smul_smul]

/-- **Proposition 11.1 for transversal quantum operations** (Gottesman, Definition 11.1 and
Proposition 11.1, pp. 179–181): let `ℱ = ⨂ i, 𝒢_i` be a transversal quantum operation on the
blocks `B` (`𝒢_i` a quantum channel on the `i`-th sites of all blocks, with Kraus family `K i`)
that is a gate gadget for the logical gate `U`: each Kraus operator `⨂ i, K i (b i)` acts on the
encoded blocks as a multiple of `U`. Then every Kraus branch `⨂ i, N i` of the faulty gadget with
a fault path `Φ` of at most `s` locations (`N i = K i (a i)` off `Φ`, arbitrary on `Φ`) satisfies
the GPP and the GCP with `s` faults. -/
theorem transversalKraus_isFTBlockGate [Nonempty L] {K : ∀ i, KrausFamily (B → X i) (B → X i)}
    (hK : ∀ i, (K i).IsTP) {U : Matrix (B → L) (B → L) ℂ}
    (hU : ∀ b : ∀ i, (K i).Index, ∃ c : ℂ,
      transversalOp (fun i => (K i).op (b i)) * blockEnc D.enc B = c • (blockEnc D.enc B * U))
    {Φ : Finset ι} {s : ℕ} (hΦ : Φ.card ≤ s) {a : ∀ i, (K i).Index}
    {N : ∀ i, Matrix (B → X i) (B → X i) ℂ} (hN : ∀ i ∉ Φ, N i = (K i).op (a i)) :
    D.IsFTBlockGate U (transversalOp N) s := by
  have hcode : ∀ b : ∀ i, (K i).Index, ∀ Ψ ∈ tensorCode C B,
      transversalOp (fun i => (K i).op (b i)) *ᵥ Ψ ∈ tensorCode C B := by
    intro b Ψ hΨ
    rw [tensorCode_eq_range D.enc] at hΨ ⊢
    obtain ⟨x, rfl⟩ := hΨ
    obtain ⟨c, hc⟩ := hU b
    refine ⟨c • (U *ᵥ x), ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul,
      Matrix.smul_mulVec]
  refine ⟨fun r _ => (transversalKraus_mapsBlockFilter hK hcode hN r).mono (fun _ => le_rfl)
    fun _ => by omega, fun r hr => D.transversalKraus_blockDecodeCorrect hK hU hN (by omega)⟩

/-- **A gate gadget that maps codewords to codewords acts on them as the gate, Kraus operator by
Kraus operator** (Definition 10.4 and the reading of Proposition 11.1, p. 179). If `G` takes every
encoded state to a state on the code space and is a gadget for the gate `U` (`D ∘ G ∘ E = U`),
then each Kraus operator of `G` acts on the encoded blocks as a multiple of `U`. -/
theorem exists_op_mul_blockEnc_eq_smul_of_isGadgetFor [Nonempty L] {U : Matrix (B → L) (B → L) ℂ}
    {G : KrausFamily (B → ∀ i, X i) (B → ∀ i, X i)}
    (hcode : ∀ ρ, blockEnc D.enc B * (blockEnc D.enc B)ᴴ *
        G.map (blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ) *
        (blockEnc D.enc B * (blockEnc D.enc B)ᴴ) =
      G.map (blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ))
    (hG : D.IsGadgetFor (fun _ : Unit => KrausFamily.single U) fun _ => G) (b : G.Index) :
    ∃ c : ℂ, G.op b * blockEnc D.enc B = c • (blockEnc D.enc B * U) := by
  have hG' : ∀ ρ, (D.blockDec B).map (G.map (blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ)) =
      U * ρ * Uᴴ := fun ρ => by
    have h := hG () ρ
    rwa [KrausFamily.map_single] at h
  have hdec : ∀ σ, (D.blockDec B).map (blockEnc D.enc B * σ * (blockEnc D.enc B)ᴴ) = σ :=
    D.blockDec_map_blockEnc
  have hEE : (blockEnc D.enc B)ᴴ * blockEnc D.enc B = 1 := blockEnc_isometry D.enc
  generalize blockEnc D.enc B = E at hcode hG' hdec hEE ⊢
  have hPh : (E * Eᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPP : E * Eᴴ * (E * Eᴴ) = E * Eᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hEE, Matrix.one_mul]
  have hPE : E * Eᴴ * E = E := by rw [Matrix.mul_assoc, hEE, Matrix.mul_one]
  have hbr := (forall_mul_mul_eq_iff_map_eq hPh hPP G).mpr fun ρ => by
    have h : E * Eᴴ * ρ * (E * Eᴴ)ᴴ = E * (Eᴴ * ρ * E) * Eᴴ := by
      rw [hPh.eq]
      simp only [Matrix.mul_assoc]
    rw [h]
    exact hcode _
  have hM : ∀ b, G.op b * E = E * (Eᴴ * G.op b * E) := by
    intro b
    have h := congrArg (· * E) (hbr b)
    simp only [Matrix.mul_assoc, hPE] at h
    rw [← h]
    simp only [Matrix.mul_assoc]
  have hsum : ∀ ρ, ∑ b, (Eᴴ * G.op b * E) * ρ * (Eᴴ * G.op b * E)ᴴ =
      ∑ _j : Unit, U * ρ * Uᴴ := by
    intro ρ
    rw [Fintype.sum_unique (fun _ : Unit => U * ρ * Uᴴ), ← hG' ρ,
      ← hdec (∑ b, (Eᴴ * G.op b * E) * ρ * (Eᴴ * G.op b * E)ᴴ)]
    congr 1
    rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc E * ((Eᴴ * G.op b * E) * ρ * (Eᴴ * G.op b * E)ᴴ) * Eᴴ
        = (E * (Eᴴ * G.op b * E)) * ρ * (E * (Eᴴ * G.op b * E))ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (G.op b * E) * ρ * (G.op b * E)ᴴ := by rw [← hM b]
      _ = G.op b * (E * ρ * Eᴴ) * (G.op b)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨V, hV⟩ := exists_eq_sum_smul_of_forall_eq (B := fun b => Eᴴ * G.op b * E)
    (A := fun _ : Unit => U) hsum b
  refine ⟨V (), ?_⟩
  rw [hM b, hV, Fintype.sum_unique (fun j : Unit => V j • U), Matrix.mul_smul]

/-- **Proposition 11.1 for transversal quantum operations** (Gottesman, Definition 11.1 and
Proposition 11.1, pp. 179–181): let `ℱ = ⨂ i, 𝒢_i` be a transversal quantum operation on the
blocks `B` (`𝒢_i` a quantum channel on the `i`-th sites of all blocks, with Kraus family `K i`)
that is a gate gadget for the logical gate `U`, that is, maps codewords correctly to codewords:
every encoded state goes to a state on the code space, and `D ∘ ℱ ∘ E = U` (eq. (10.5)). Then
every Kraus branch `⨂ i, N i` of the faulty gadget with a fault path `Φ` of at most `s` locations
(`N i = K i (a i)` off `Φ`, arbitrary on `Φ`) satisfies the GPP and the GCP with `s` faults. -/
theorem transversalKraus_isFTBlockGate_of_isGadgetFor [Nonempty L]
    {K : ∀ i, KrausFamily (B → X i) (B → X i)} (hK : ∀ i, (K i).IsTP)
    {U : Matrix (B → L) (B → L) ℂ}
    (hcode : ∀ ρ, blockEnc D.enc B * (blockEnc D.enc B)ᴴ *
        (transversalKraus K).map (blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ) *
        (blockEnc D.enc B * (blockEnc D.enc B)ᴴ) =
      (transversalKraus K).map (blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ))
    (hG : D.IsGadgetFor (fun _ : Unit => KrausFamily.single U) fun _ => transversalKraus K)
    {Φ : Finset ι} {s : ℕ} (hΦ : Φ.card ≤ s) {a : ∀ i, (K i).Index}
    {N : ∀ i, Matrix (B → X i) (B → X i) ℂ} (hN : ∀ i ∉ Φ, N i = (K i).op (a i)) :
    D.IsFTBlockGate U (transversalOp N) s :=
  D.transversalKraus_isFTBlockGate hK
    (fun b => D.exists_op_mul_blockEnc_eq_smul_of_isGadgetFor hcode hG b) hΦ hN

end IdealDecoder

end QCode
