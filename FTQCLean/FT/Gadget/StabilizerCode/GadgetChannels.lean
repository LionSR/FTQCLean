/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.StabilizerCode.MultiBlock
import FTQCLean.FT.Gadget.PersistentEnvironment
import QICLean.Channel.KrausMap.KrausFreedom

/-!
# The fault-tolerance properties as equations of CP maps

Gottesman defines the properties of fault-tolerant gadgets by equations between pictures, and each
picture is a completely positive map (Section 10.2). `FTQCLean.FT.Gadget.StabilizerCode.Gadgets`
states them for one Kraus branch of a gadget. Here we prove, for an arbitrary code, that a
trace-preserving gadget satisfies the printed equation of CP maps exactly when each of its Kraus
branches satisfies the operator condition. We also prove Theorem 10.3 as an equation of CP maps,
with the environment traced out at the end, and we state Definition 10.4.

The step from the branches to the maps is the following. For a corrupted encoder `F U₀` (`U₀` the
encoder, `F` an error that the ideal decoder corrects) each decoder branch after the gadget is a
multiple `a F • U` of the logical operator, and each decoder branch before the gadget is a multiple
`c F • 1`. Since the decoders and the gadget preserve the trace, the amplitudes `a F` and `c F`
have the same inner products, those of the operators `F U₀`. The converse is the freedom of
Kraus operators.

## Main definitions

* `QCode.IdealDecoder.IsGadgetFor`: Definition 10.4, eq. (10.5).

## Main statements

* `QCode.DecodeCorrectWith.sum_map_eq`: the step above for two families of branches.
* `QCode.decodeCorrectWith_iff_map_eq`: decoder correctness of all branches is the equation of CP
  maps.
* `QCode.IdealDecoder.isFTGate_iff_map`, `isFTBlockGate_iff_map`, `isFTEC_iff_map`,
  `isFTPrep_iff_map`, `isFTMeas_iff_map`: **Definitions 10.10, 10.11 and 10.13–10.18 as printed**.
* `QCode.IdealDecoder.isGadgetFor_of_isFTBlockGate`: a fault-tolerant gate gadget without faults is
  a gadget for its gate.
* `QCode.IdealDecoder.map_partialTraceRight_eq`,
  `PersistentEnv.SeqGadget.map_partialTraceRight_eq_of_forall_pauli`: **Theorem 10.3 for the
  correctness properties**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definitions 10.4, 10.10, 10.11, 10.13–10.18, eqs. (10.5), (10.11)–(10.14), (10.19)–(10.24),
Theorem 10.3 and Figure 10.4.
-/

open Matrix
open scoped Kronecker

namespace QCode

/-! ### Projections and Kraus families -/

section Kraus

variable {n n' m : Type} [Fintype n] [Fintype m]

/-- **Freedom of Kraus operators**, for families of any sizes: if two finite families of matrices
have the same map, each operator of the first is a linear combination of the operators of the
second. -/
theorem exists_eq_sum_smul_of_forall_eq [Finite n'] {ι κ : Type} [Fintype ι] [Fintype κ]
    {B : ι → Matrix n' n ℂ} {A : κ → Matrix n' n ℂ}
    (h : ∀ ρ : Matrix n n ℂ, ∑ i, B i * ρ * (B i)ᴴ = ∑ j, A j * ρ * (A j)ᴴ) (i : ι) :
    ∃ V : κ → ℂ, B i = ∑ j, V j • A j := by
  classical
  have := Fintype.ofFinite n'
  let e := Fintype.equivFin n
  let e' := Fintype.equivFin n'
  let B' : ι ⊕ κ → Matrix (Fin (Fintype.card n')) (Fin (Fintype.card n)) ℂ :=
    Sum.elim (fun i => Matrix.reindex e' e (B i)) 0
  let A' : κ → Matrix (Fin (Fintype.card n')) (Fin (Fintype.card n)) ℂ :=
    fun j => Matrix.reindex e' e (A j)
  have key : ∀ (M : Matrix n' n ℂ) (ρ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ),
      Matrix.reindex e' e M * ρ * (Matrix.reindex e' e M)ᴴ =
        Matrix.reindex e' e' (M * Matrix.reindex e.symm e.symm ρ * Mᴴ) := by
    intro M ρ
    ext a b
    simp only [Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply, Equiv.symm_symm]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    simp
  have hBA : ∀ ρ, ∑ x, B' x * ρ * (B' x)ᴴ = ∑ j, A' j * ρ * (A' j)ᴴ := by
    intro ρ
    rw [Fintype.sum_sum_type]
    simp only [B', A', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.zero_mul,
      Finset.sum_const_zero, add_zero, key]
    have h1 := congrArg (Matrix.reindexLinearEquiv ℂ ℂ e' e') (h (Matrix.reindex e.symm e.symm ρ))
    simpa only [map_sum, Matrix.coe_reindexLinearEquiv] using h1
  obtain ⟨V, -, hV⟩ := kraus_rectangular_freedom' B' A' hBA (by simp)
  refine ⟨V (Sum.inl i), (Matrix.reindex e' e).injective ?_⟩
  have h2 := hV (Sum.inl i)
  simp only [B', A', Sum.elim_inl] at h2
  rw [h2]
  have h3 := map_sum (Matrix.reindexLinearEquiv ℂ ℂ e' e) (fun j => V (Sum.inl i) j • A j)
    Finset.univ
  simpa only [map_smul, Matrix.coe_reindexLinearEquiv] using h3.symm

/-- **Propagation as an equation of CP maps.** Each branch of a gadget `G` maps the range of the
projector `P` into the range of the projector `Q` exactly when `Q` after `G` changes nothing on
the inputs filtered by `P`: `Q G(P ρ P) Q = G(P ρ P)` for every `ρ`. This is the form of the
pictures (10.11), (10.12), (10.19) and (10.23). -/
theorem forall_mul_mul_eq_iff_map_eq [Fintype n'] {P : Matrix m m ℂ} {Q : Matrix n' n' ℂ}
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (G : KrausFamily m n') :
    (∀ b, Q * G.op b * P = G.op b * P) ↔
      ∀ ρ, Q * G.map (P * ρ * Pᴴ) * Q = G.map (P * ρ * Pᴴ) := by
  have h1 : ∀ ρ, G.map (P * ρ * Pᴴ) = ∑ b, (G.op b * P) * ρ * (G.op b * P)ᴴ := by
    intro ρ
    rw [KrausFamily.map_apply]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h2 : ∀ ρ, Q * G.map (P * ρ * Pᴴ) * Q =
      ∑ b, (Q * G.op b * P) * ρ * (Q * G.op b * P)ᴴ := by
    intro ρ
    rw [h1, Matrix.mul_sum, Matrix.sum_mul]
    simp only [conjTranspose_mul, Matrix.mul_assoc, hQ.eq]
  constructor
  · intro h ρ
    rw [h2, h1]
    simp only [h]
  · intro h b
    obtain ⟨V, hV⟩ := exists_eq_sum_smul_of_forall_eq (B := fun b => G.op b * P)
      (A := fun b => Q * G.op b * P) (fun ρ => by rw [← h1, ← h2, h]) b
    change G.op b * P = _ at hV
    rw [Matrix.mul_assoc, hV, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]

end Kraus

/-! ### Decoder correctness as an equation of CP maps -/

section DecodeCorrect

variable {n n' L L' : Type} [Fintype n] [Fintype n'] [Fintype L]

/-- An operator whose range consists of corrupted codewords `F (U₀ x)`, `F ∈ W`, is a sum of
products `F U₀ R`. -/
theorem mem_span_mul_enc_mul {Uenc : Matrix n L ℂ}
    {W : Submodule ℂ (Matrix n n ℂ)} {P : Matrix n n ℂ}
    (hP : ∀ v, P *ᵥ v ∈ errorRange Uenc W) :
    P ∈ Submodule.span ℂ {X : Matrix n n ℂ | ∃ F ∈ W, ∃ R : Matrix L n ℂ, X = F * Uenc * R} := by
  classical
  have hvec : ∀ w ∈ errorRange Uenc W, ∀ y : n → ℂ, vecMulVec w y ∈
      Submodule.span ℂ {X : Matrix n n ℂ | ∃ F ∈ W, ∃ R : Matrix L n ℂ, X = F * Uenc * R} := by
    intro w hw y
    induction hw using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨F, hF, x, rfl⟩ := hφ
      refine Submodule.subset_span ⟨F, hF, vecMulVec x y, ?_⟩
      rw [mul_vecMulVec, mulVec_mulVec]
    | zero =>
      rw [zero_vecMulVec]
      exact Submodule.zero_mem _
    | add v w _ _ hv hw =>
      rw [add_vecMulVec]
      exact Submodule.add_mem _ hv hw
    | smul c v _ hv =>
      rw [smul_vecMulVec]
      exact Submodule.smul_mem _ c hv
  have h : P = ∑ i, vecMulVec (P *ᵥ Pi.single i 1) (Pi.single i 1) := by
    ext a b
    simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => hvec _ (hP _) _

/-- A sum of products `F U₀ R` with `F ∈ W` has corrupted codewords as its range. -/
theorem mulVec_mem_errorRange_of_mem_span {Uenc : Matrix n L ℂ}
    {W : Submodule ℂ (Matrix n n ℂ)} {Y : Matrix n n ℂ}
    (hY : Y ∈ Submodule.span ℂ {X : Matrix n n ℂ | ∃ F ∈ W, ∃ R : Matrix L n ℂ,
      X = F * Uenc * R}) (v : n → ℂ) : Y *ᵥ v ∈ errorRange Uenc W := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨F, hF, R, rfl⟩ := hY
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact mulVec_mem_errorRange hF _
  | zero =>
    rw [zero_mulVec]
    exact Submodule.zero_mem _
  | add Y Z _ _ hY hZ =>
    rw [add_mulVec]
    exact Submodule.add_mem _ hY hZ
  | smul c Y _ hY =>
    rw [smul_mulVec]
    exact Submodule.smul_mem _ c hY

/-- An ideal-decoder correct operator, applied to a corrupted encoder `F U₀` that passes the
filter `P`, gives a multiple of the logical operator on every branch of the output decoder. -/
theorem DecodeCorrectWith.exists_scalar [DecidableEq L] {Uenc : Matrix n L ℂ}
    {Din : KrausFamily n L} {W : Submodule ℂ (Matrix n n ℂ)}
    (hW : ∀ E ∈ W, ∀ j, ∃ c : ℂ, Din.op j * E * Uenc = c • 1) {P : Matrix n n ℂ}
    (hP : ∀ w ∈ errorRange Uenc W, P *ᵥ w = w) {Dout : KrausFamily n' L'} {U : Matrix L' L ℂ}
    {op : Matrix n' n ℂ} (h : DecodeCorrectWith Din P Dout U op) {F : Matrix n n ℂ} (hF : F ∈ W)
    (k : Dout.Index) : ∃ a : ℂ, Dout.op k * op * (F * Uenc) = a • U := by
  obtain ⟨A, hA⟩ := h
  choose c hc using hW F hF
  have hPF : P * (F * Uenc) = F * Uenc := by
    refine Matrix.mulVec_injective <| funext <| fun x => ?_
    simp only [← Matrix.mulVec_mulVec]
    exact hP _ (mulVec_mem_errorRange hF x)
  refine ⟨∑ j, A k j * c j, ?_⟩
  calc Dout.op k * op * (F * Uenc) = Dout.op k * op * P * (F * Uenc) := by
        rw [Matrix.mul_assoc _ P, hPF]
    _ = ∑ j, A k j • (U * (Din.op j * F * Uenc)) := by
        rw [hA, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_assoc _ P, hPF]
        simp only [Matrix.mul_assoc]
    _ = (∑ j, A k j * c j) • U := by
        simp only [hc, Matrix.mul_smul, Matrix.mul_one, smul_smul, Finset.sum_smul]

variable [Fintype L'] [DecidableEq n] [DecidableEq n'] [DecidableEq L] [Nonempty L]

/-- **From branches to CP maps.** Let `Din` and `Dout` be trace-preserving decoders, let `Din` undo
the errors of `W` on the encoder `U₀` up to scalars, let `P` project onto the corrupted codewords
of `W`, and let `U` be an isometry of the logical systems. Let `K b` and `K' b` be two families of
branches, all ideal-decoder correct for `U`, with `∑ b, (K' b)ᴴ K b = δ`. Then
`∑ b, Dout (K b (P ρ Pᴴ) (K' b)ᴴ) = δ U Din (P ρ Pᴴ) Uᴴ`.

For `K' = K` and `δ = 1` this is the equation of CP maps for a gadget. Two different families occur
when an environment is traced out: they belong to two basis states of the environment. -/
theorem DecodeCorrectWith.sum_map_eq {Uenc : Matrix n L ℂ} {Din : KrausFamily n L}
    (hDin : Din.IsTP) {Dout : KrausFamily n' L'} (hDout : Dout.IsTP)
    {W : Submodule ℂ (Matrix n n ℂ)}
    (hW : ∀ E ∈ W, ∀ j, ∃ c : ℂ, Din.op j * E * Uenc = c • 1) {P : Matrix n n ℂ}
    (hP : ∀ v, P *ᵥ v ∈ errorRange Uenc W) (hP' : ∀ w ∈ errorRange Uenc W, P *ᵥ w = w)
    {U : Matrix L' L ℂ} (hU : Uᴴ * U = 1) {Bt : Type*} [Fintype Bt] {K K' : Bt → Matrix n' n ℂ}
    {δ : ℂ} (hK : ∑ b, (K' b)ᴴ * K b = δ • 1) (h : ∀ b, DecodeCorrectWith Din P Dout U (K b))
    (h' : ∀ b, DecodeCorrectWith Din P Dout U (K' b)) (ρ : Matrix n n ℂ) :
    ∑ b, Dout.map (K b * (P * ρ * Pᴴ) * (K' b)ᴴ) = δ • (U * Din.map (P * ρ * Pᴴ) * Uᴴ) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty L›
  -- the sesquilinear form of the equation on the operators `F U₀ R`
  have base : ∀ F ∈ W, ∀ R : Matrix L n ℂ, ∀ F' ∈ W, ∀ R' : Matrix L n ℂ,
      ∑ b, ∑ k, (Dout.op k * K b * (F * Uenc * R)) * ρ * (Dout.op k * K' b * (F' * Uenc * R'))ᴴ =
        δ • ∑ j, (U * Din.op j * (F * Uenc * R)) * ρ * (U * Din.op j * (F' * Uenc * R'))ᴴ := by
    intro F hF R F' hF' R'
    choose a ha using fun b k => (h b).exists_scalar hW hP' hF k
    choose a' ha' using fun b k => (h' b).exists_scalar hW hP' hF' k
    choose c hc using hW F hF
    choose c' hc' using hW F' hF'
    have hs : ∑ b, ∑ k, star (a' b k) * a b k = δ * ∑ j, star (c' j) * c j := by
      have h1 : ∀ b, (F' * Uenc)ᴴ * ((K' b)ᴴ * K b) * (F * Uenc) =
          (∑ k, star (a' b k) * a b k) • (1 : Matrix L L ℂ) := by
        intro b
        rw [hDout.conjTranspose_mul_mul_eq_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ha, ha', conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
      have h2 : Uencᴴ * (F'ᴴ * F) * Uenc = (∑ j, star (c' j) * c j) • (1 : Matrix L L ℂ) := by
        rw [hDin.conjTranspose_mul_mul_eq_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc, hc', conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_one,
          Matrix.one_mul, smul_smul]
      have h3 : (∑ b, ∑ k, star (a' b k) * a b k) • (1 : Matrix L L ℂ) =
          (δ * ∑ j, star (c' j) * c j) • (1 : Matrix L L ℂ) := by
        rw [Finset.sum_smul, ← smul_smul, ← h2]
        simp only [← h1]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, hK, Matrix.mul_smul, Matrix.smul_mul]
        simp only [conjTranspose_mul, Matrix.mul_one, Matrix.mul_assoc]
      have h4 := congrFun (congrFun h3 x₀) x₀
      simpa using h4
    have hs' : ∑ b, ∑ k, a b k * star (a' b k) = δ * ∑ j, c j * star (c' j) := by
      simpa only [mul_comm] using hs
    have hl : ∀ b k, (Dout.op k * K b * (F * Uenc * R)) * ρ *
        (Dout.op k * K' b * (F' * Uenc * R'))ᴴ =
          (a b k * star (a' b k)) • ((U * R) * ρ * (U * R')ᴴ) := by
      intro b k
      rw [← Matrix.mul_assoc _ (F * Uenc) R, ← Matrix.mul_assoc _ (F' * Uenc) R', ha, ha']
      simp only [Matrix.smul_mul, conjTranspose_smul, Matrix.mul_smul, smul_smul]
      rw [mul_comm]
    have hr : ∀ j, (U * Din.op j * (F * Uenc * R)) * ρ * (U * Din.op j * (F' * Uenc * R'))ᴴ =
        (c j * star (c' j)) • ((U * R) * ρ * (U * R')ᴴ) := by
      intro j
      have e1 : U * Din.op j * (F * Uenc * R) = U * (Din.op j * F * Uenc) * R := by
        simp only [Matrix.mul_assoc]
      have e2 : U * Din.op j * (F' * Uenc * R') = U * (Din.op j * F' * Uenc) * R' := by
        simp only [Matrix.mul_assoc]
      rw [e1, e2, hc, hc']
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, conjTranspose_smul, smul_smul]
      rw [mul_comm]
    simp only [hl, hr, ← Finset.sum_smul, smul_smul, hs']
  -- the equation for all operators with corrupted codewords as range
  have ext1 : ∀ X ∈ Submodule.span ℂ {X : Matrix n n ℂ | ∃ F ∈ W, ∃ R : Matrix L n ℂ,
        X = F * Uenc * R},
      ∀ F' ∈ W, ∀ R' : Matrix L n ℂ,
      ∑ b, ∑ k, (Dout.op k * K b * X) * ρ * (Dout.op k * K' b * (F' * Uenc * R'))ᴴ =
        δ • ∑ j, (U * Din.op j * X) * ρ * (U * Din.op j * (F' * Uenc * R'))ᴴ := by
    intro X hX F' hF' R'
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨F, hF, R, rfl⟩ := hX
      exact base F hF R F' hF' R'
    | zero => simp
    | add X Y _ _ hX hY =>
      simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add, hX, hY]
    | smul c X _ hX =>
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, hX]
      rw [smul_comm]
  have ext2 : ∀ X ∈ Submodule.span ℂ {X : Matrix n n ℂ | ∃ F ∈ W, ∃ R : Matrix L n ℂ,
        X = F * Uenc * R},
      ∀ Y ∈ Submodule.span ℂ {X : Matrix n n ℂ | ∃ F ∈ W, ∃ R : Matrix L n ℂ, X = F * Uenc * R},
      ∑ b, ∑ k, (Dout.op k * K b * X) * ρ * (Dout.op k * K' b * Y)ᴴ =
        δ • ∑ j, (U * Din.op j * X) * ρ * (U * Din.op j * Y)ᴴ := by
    intro X hX Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨F', hF', R', rfl⟩ := hY
      exact ext1 X hX F' hF' R'
    | zero => simp
    | add Y Z _ _ hY hZ =>
      simp only [Matrix.mul_add, conjTranspose_add, Finset.sum_add_distrib, smul_add, hY, hZ]
    | smul c Y _ hY =>
      simp only [Matrix.mul_smul, conjTranspose_smul, ← Finset.smul_sum, hY]
      rw [smul_comm]
  have hPm := mem_span_mul_enc_mul hP
  have hmain := ext2 P hPm P hPm
  have hL : ∀ b, Dout.map (K b * (P * ρ * Pᴴ) * (K' b)ᴴ) =
      ∑ k, (Dout.op k * K b * P) * ρ * (Dout.op k * K' b * P)ᴴ := by
    intro b
    rw [KrausFamily.map_apply]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hR : U * Din.map (P * ρ * Pᴴ) * Uᴴ =
      ∑ j, (U * Din.op j * P) * ρ * (U * Din.op j * P)ᴴ := by
    rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [hL, hR, hmain]

/-- **Decoder correctness is the printed equation of CP maps** (eqs. (10.13), (10.14), (10.24)).
Under the assumptions of `DecodeCorrectWith.sum_map_eq`, all branches of a trace-preserving gadget
`G` are ideal-decoder correct for `U` on the states filtered by `P` exactly when
`Dout (G (P ρ Pᴴ)) = U Din (P ρ Pᴴ) Uᴴ` for every `ρ`. -/
theorem decodeCorrectWith_iff_map_eq {Uenc : Matrix n L ℂ} {Din : KrausFamily n L}
    (hDin : Din.IsTP) {Dout : KrausFamily n' L'} (hDout : Dout.IsTP)
    {W : Submodule ℂ (Matrix n n ℂ)}
    (hW : ∀ E ∈ W, ∀ j, ∃ c : ℂ, Din.op j * E * Uenc = c • 1) {P : Matrix n n ℂ}
    (hP : ∀ v, P *ᵥ v ∈ errorRange Uenc W) (hP' : ∀ w ∈ errorRange Uenc W, P *ᵥ w = w)
    {U : Matrix L' L ℂ} (hU : Uᴴ * U = 1) {G : KrausFamily n n'} (hG : G.IsTP) :
    (∀ b, DecodeCorrectWith Din P Dout U (G.op b)) ↔
      ∀ ρ, Dout.map (G.map (P * ρ * Pᴴ)) = U * Din.map (P * ρ * Pᴴ) * Uᴴ := by
  constructor
  · intro h ρ
    have h1 := DecodeCorrectWith.sum_map_eq hDin hDout hW hP hP' hU (K := G.op) (K' := G.op)
      (δ := 1) (by rw [one_smul]; exact hG) h h ρ
    rw [one_smul] at h1
    rw [G.map_apply, map_sum, h1]
  · intro h
    have hL : ∀ ρ, Dout.map (G.map (P * ρ * Pᴴ)) =
        ∑ x : Dout.Index × G.Index, (Dout.op x.1 * G.op x.2 * P) * ρ *
          (Dout.op x.1 * G.op x.2 * P)ᴴ := by
      intro ρ
      rw [Dout.map_apply, G.map_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have hR : ∀ ρ, U * Din.map (P * ρ * Pᴴ) * Uᴴ =
        ∑ j, (U * Din.op j * P) * ρ * (U * Din.op j * P)ᴴ := by
      intro ρ
      rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    intro b
    choose A hA using fun k => exists_eq_sum_smul_of_forall_eq
      (B := fun x : Dout.Index × G.Index => Dout.op x.1 * G.op x.2 * P)
      (A := fun j => U * Din.op j * P) (fun ρ => by rw [← hL, ← hR, h]) (k, b)
    exact ⟨A, hA⟩

/-- **Decoder correctness with an environment that is traced out** (Theorem 10.3 for the
correctness properties, Figure 10.4). The branches `G b` of a gadget act on the system and an
environment `E` and together preserve the trace. If every block of every `G b` between basis
states of the environment is ideal-decoder correct for `U`, then for every input `ρ` of system and
environment, entangled or not, the gadget followed by the trace over the environment and by the
output decoder is the trace over the environment followed by the input decoder and by `U`. -/
theorem DecodeCorrectWith.map_partialTraceRight_eq {Uenc : Matrix n L ℂ} {Din : KrausFamily n L}
    (hDin : Din.IsTP) {Dout : KrausFamily n' L'} (hDout : Dout.IsTP)
    {W : Submodule ℂ (Matrix n n ℂ)}
    (hW : ∀ E ∈ W, ∀ j, ∃ c : ℂ, Din.op j * E * Uenc = c • 1) {P : Matrix n n ℂ}
    (hP : ∀ v, P *ᵥ v ∈ errorRange Uenc W) (hP' : ∀ w ∈ errorRange Uenc W, P *ᵥ w = w)
    {U : Matrix L' L ℂ} (hU : Uᴴ * U = 1) {Bt E : Type*} [Fintype Bt] [Fintype E] [DecidableEq E]
    {G : Bt → Matrix (n' × E) (n × E) ℂ} (hG : ∑ b, (G b)ᴴ * G b = 1)
    (h : ∀ b e e', DecodeCorrectWith Din P Dout U (PersistentEnv.envBlock (G b) e e'))
    (ρ : Matrix (n × E) (n × E) ℂ) :
    Dout.map (∑ b, partialTraceRight (G b * ((P ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
        (P ⊗ₖ (1 : Matrix E E ℂ))ᴴ) * (G b)ᴴ)) =
      U * Din.map (P * partialTraceRight ρ * Pᴴ) * Uᴴ := by
  have tr : ∀ {m : Type} (M : Matrix (m × E) (m × E) ℂ),
      partialTraceRight M = ∑ e, PersistentEnv.envBlock M e e := by
    intro m M
    ext x y
    simp [partialTraceRight_apply, PersistentEnv.envBlock, Matrix.sum_apply]
  have hstar : ∀ {m m' : Type} (M : Matrix (m × E) (m' × E) ℂ) (e e' : E),
      PersistentEnv.envBlock Mᴴ e e' = (PersistentEnv.envBlock M e' e)ᴴ := fun _ _ _ => rfl
  have hblock : ∀ e₁ e₂, PersistentEnv.envBlock ((P ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
      (P ⊗ₖ (1 : Matrix E E ℂ))ᴴ) e₁ e₂ = P * PersistentEnv.envBlock ρ e₁ e₂ * Pᴴ := by
    intro e₁ e₂
    rw [← conjTranspose_conjTranspose (_ * _ * _), hstar, conjTranspose_mul,
      conjTranspose_conjTranspose, PersistentEnv.envBlock_kronecker_one_mul, hstar,
      PersistentEnv.envBlock_kronecker_one_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have hK : ∀ e₁ e₂, ∑ x : Bt × E, (PersistentEnv.envBlock (G x.1) x.2 e₂)ᴴ *
      PersistentEnv.envBlock (G x.1) x.2 e₁ =
        (if e₁ = e₂ then (1 : ℂ) else 0) • (1 : Matrix n n ℂ) := by
    intro e₁ e₂
    have h1 : ∑ b, PersistentEnv.envBlock ((G b)ᴴ * G b) e₂ e₁ =
        PersistentEnv.envBlock (1 : Matrix (n × E) (n × E) ℂ) e₂ e₁ := by
      rw [← hG]
      exact (map_sum (PersistentEnv.envBlockLM (Y := n) (X := n) e₂ e₁) _ _).symm
    rw [Fintype.sum_prod_type]
    simp only [← hstar, ← PersistentEnv.envBlock_mul]
    rw [h1]
    ext x y
    by_cases he : e₁ = e₂
    · subst he
      simp [PersistentEnv.envBlock, Matrix.one_apply]
    · simp [PersistentEnv.envBlock, he, Ne.symm he]
  have hL : ∀ b, partialTraceRight (G b * ((P ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
      (P ⊗ₖ (1 : Matrix E E ℂ))ᴴ) * (G b)ᴴ) = ∑ e, ∑ e₂, ∑ e₁,
        PersistentEnv.envBlock (G b) e e₁ * (P * PersistentEnv.envBlock ρ e₁ e₂ * Pᴴ) *
          (PersistentEnv.envBlock (G b) e e₂)ᴴ := by
    intro b
    rw [tr]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [PersistentEnv.envBlock_mul]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [PersistentEnv.envBlock_mul, Matrix.sum_mul, hstar]
    simp only [hblock]
  have hsum : ∀ e₁ e₂, ∑ x : Bt × E, Dout.map (PersistentEnv.envBlock (G x.1) x.2 e₁ *
      (P * PersistentEnv.envBlock ρ e₁ e₂ * Pᴴ) * (PersistentEnv.envBlock (G x.1) x.2 e₂)ᴴ) =
        (if e₁ = e₂ then (1 : ℂ) else 0) •
          (U * Din.map (P * PersistentEnv.envBlock ρ e₁ e₂ * Pᴴ) * Uᴴ) := fun e₁ e₂ =>
    DecodeCorrectWith.sum_map_eq hDin hDout hW hP hP' hU (hK e₁ e₂) (fun x => h x.1 x.2 e₁)
      (fun x => h x.1 x.2 e₂) _
  calc Dout.map (∑ b, partialTraceRight (G b * ((P ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
        (P ⊗ₖ (1 : Matrix E E ℂ))ᴴ) * (G b)ᴴ))
      = ∑ x : Bt × E, ∑ e₂, ∑ e₁, Dout.map (PersistentEnv.envBlock (G x.1) x.2 e₁ *
          (P * PersistentEnv.envBlock ρ e₁ e₂ * Pᴴ) *
            (PersistentEnv.envBlock (G x.1) x.2 e₂)ᴴ) := by
        simp only [hL, map_sum, Fintype.sum_prod_type]
    _ = ∑ e₂, ∑ e₁, ∑ x : Bt × E, Dout.map (PersistentEnv.envBlock (G x.1) x.2 e₁ *
          (P * PersistentEnv.envBlock ρ e₁ e₂ * Pᴴ) *
            (PersistentEnv.envBlock (G x.1) x.2 e₂)ᴴ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e₂ _ => Finset.sum_comm
    _ = ∑ e, U * Din.map (P * PersistentEnv.envBlock ρ e e * Pᴴ) * Uᴴ := by
        simp only [hsum, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
    _ = U * Din.map (P * partialTraceRight ρ * Pᴴ) * Uᴴ := by
        rw [tr, Matrix.mul_sum, Matrix.sum_mul, map_sum, Matrix.mul_sum, Matrix.sum_mul]

end DecodeCorrect

/-! ### The definitions of Section 10.2 as printed -/

section Printed

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  (D : IdealDecoder C t L)

/-- **Eqs. (10.11) and (10.23) as printed:** all branches of `G` map the `r`-filtered states to
`s`-filtered states exactly when the `s`-filter after the `r`-filter and `G` changes nothing. -/
theorem forall_mapsFilter_iff_map {r s : ℕ} (G : KrausFamily (∀ i, X i) (∀ i, X i)) :
    (∀ b, MapsFilter C r s (G.op b)) ↔ ∀ ρ,
      filterProj C s * G.map (filterProj C r * ρ * filterProj C r) * filterProj C s =
        G.map (filterProj C r * ρ * filterProj C r) := by
  have h := forall_mul_mul_eq_iff_map_eq (P := filterProj C r) (filterProj_isHermitian C s)
    (filterProj_mul_self C s) G
  rw [(filterProj_isHermitian C r).eq] at h
  rw [← h]
  exact forall_congr' fun b => mapsFilter_iff_filterProj

namespace IdealDecoder

/-- **Eqs. (10.13) and (10.24) as printed:** all branches of a trace-preserving `G` are correct on
the `r`-filtered states exactly when `D ∘ G` and `U ∘ D` agree after the `r`-filter. -/
theorem forall_decodeCorrect_iff_map [Nonempty L] {r : ℕ} (hr : r ≤ t) {U : Matrix L L ℂ}
    (hU : Uᴴ * U = 1) {G : KrausFamily (∀ i, X i) (∀ i, X i)} (hG : G.IsTP) :
    (∀ b, D.DecodeCorrect r U (G.op b)) ↔ ∀ ρ,
      D.dec.map (G.map (filterProj C r * ρ * filterProj C r)) =
        U * D.dec.map (filterProj C r * ρ * filterProj C r) * Uᴴ := by
  have h := decodeCorrectWith_iff_map_eq D.isTP D.isTP
    (fun _ hE j => D.exists_scalar_of_le hr hE j)
    (fun v => filterSpace_eq_errorRange D.enc r ▸ filterProj_mulVec_mem C r v)
    (fun w hw => filterProj_mulVec_eq_self_iff.mpr (filterSpace_eq_errorRange D.enc r ▸ hw)) hU hG
  rwa [(filterProj_isHermitian C r).eq] at h

/-- **Definitions 10.10 and 10.11 as printed.** Every branch of a trace-preserving gate gadget
`G` with `s` faults satisfies `IsFTGate` exactly when, whenever `r + s ≤ t`, the CP map `G`
satisfies eq. (10.11), `Π_{r+s} ∘ G ∘ Π_r = G ∘ Π_r`, and eq. (10.13),
`D ∘ G ∘ Π_r = U ∘ D ∘ Π_r`. -/
theorem isFTGate_iff_map [Nonempty L] {U : Matrix L L ℂ} (hU : Uᴴ * U = 1)
    {G : KrausFamily (∀ i, X i) (∀ i, X i)} (hG : G.IsTP) (s : ℕ) :
    (∀ b, D.IsFTGate U (G.op b) s) ↔ ∀ r, r + s ≤ t →
      (∀ ρ, filterProj C (r + s) * G.map (filterProj C r * ρ * filterProj C r) *
        filterProj C (r + s) = G.map (filterProj C r * ρ * filterProj C r)) ∧
      ∀ ρ, D.dec.map (G.map (filterProj C r * ρ * filterProj C r)) =
        U * D.dec.map (filterProj C r * ρ * filterProj C r) * Uᴴ := by
  constructor
  · intro h r hr
    exact ⟨(forall_mapsFilter_iff_map G).mp fun b => (h b).gpp r hr,
      (D.forall_decodeCorrect_iff_map (by omega) hU hG).mp fun b => (h b).gcp r hr⟩
  · intro h b
    exact ⟨fun r hr => (forall_mapsFilter_iff_map G).mpr (h r hr).1 b,
      fun r hr => (D.forall_decodeCorrect_iff_map (by omega) hU hG).mpr (h r hr).2 b⟩

/-- **Definitions 10.16–10.18 as printed.** Every branch of a trace-preserving error-correction
gadget `G` with `s` faults satisfies `IsFTEC` exactly when the CP map `G` satisfies eq. (10.23),
`Π_s ∘ G = G`, if `s ≤ t`, and eq. (10.24), `D ∘ G ∘ Π_r = D ∘ Π_r`, whenever `r + s ≤ t`. -/
theorem isFTEC_iff_map [Nonempty L] {G : KrausFamily (∀ i, X i) (∀ i, X i)} (hG : G.IsTP)
    (s : ℕ) :
    (∀ b, D.IsFTEC (G.op b) s) ↔
      (s ≤ t → ∀ ρ, filterProj C s * G.map ρ * filterProj C s = G.map ρ) ∧
      ∀ r, r + s ≤ t → ∀ ρ, D.dec.map (G.map (filterProj C r * ρ * filterProj C r)) =
        D.dec.map (filterProj C r * ρ * filterProj C r) := by
  have h1 := forall_mul_mul_eq_iff_map_eq (P := (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ))
    (filterProj_isHermitian C s) (filterProj_mul_self C s) G
  simp only [Matrix.mul_one, Matrix.one_mul, conjTranspose_one] at h1
  have h2 : ∀ b, G.op b ∈ recoversSpace C s ↔ filterProj C s * G.op b = G.op b := by
    intro b
    constructor
    · intro h
      refine Matrix.mulVec_injective <| funext <| fun ψ => ?_
      rw [← mulVec_mulVec]
      exact filterProj_mulVec_eq_self_iff.mpr (h ψ)
    · intro h ψ
      rw [← h, ← mulVec_mulVec]
      exact filterProj_mulVec_mem C s _
  have h3 : ∀ r, r + s ≤ t → ((∀ b, D.DecodeCorrect r 1 (G.op b)) ↔ ∀ ρ,
      D.dec.map (G.map (filterProj C r * ρ * filterProj C r)) =
        D.dec.map (filterProj C r * ρ * filterProj C r)) := by
    intro r hr
    have h := D.forall_decodeCorrect_iff_map (r := r) (by omega) (U := 1) (by simp) hG
    simpa only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] using h
  constructor
  · intro h
    exact ⟨fun hs => h1.mp fun b => (h2 b).mp ((h b).ecrp hs),
      fun r hr => (h3 r hr).mp fun b => (h b).eccp r hr⟩
  · intro h b
    exact ⟨fun hs => (h2 b).mpr (h1.mpr (h.1 hs) b), fun r hr => (h3 r hr).mpr (h.2 r hr) b⟩

/-- **Definitions 10.13 and 10.14 as printed.** Let `ψ b` be the output vectors of the branches of
a preparation gadget with `s` faults, of total probability one, and let `v` be the unit vector to
prepare. Every branch satisfies `IsFTPrep` exactly when, if `s ≤ t`, the output state
`σ = ∑ b, |ψ b⟩⟨ψ b|` satisfies eq. (10.19), `Π_s σ Π_s = σ`, and eq. (10.20), `D(σ) = |v⟩⟨v|`. -/
theorem isFTPrep_iff_map {Bt : Type} [Fintype Bt] {ψ : Bt → (∀ i, X i) → ℂ}
    (hψ : ∑ b, star (ψ b) ⬝ᵥ ψ b = 1) {v : L → ℂ} (hv : star v ⬝ᵥ v = 1) (s : ℕ) :
    (∀ b, D.IsFTPrep v (ψ b) s) ↔ (s ≤ t →
      filterProj C s * (∑ b, vecMulVec (ψ b) (star (ψ b))) * filterProj C s =
          ∑ b, vecMulVec (ψ b) (star (ψ b)) ∧
        D.dec.map (∑ b, vecMulVec (ψ b) (star (ψ b))) = vecMulVec v (star v)) := by
  let G : KrausFamily Unit (∀ i, X i) := ⟨Bt, fun b => replicateCol Unit (ψ b)⟩
  have hG : G.map 1 = ∑ b, vecMulVec (ψ b) (star (ψ b)) := by
    rw [KrausFamily.map_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    ext x y
    simp [G, Matrix.mul_apply, vecMulVec_apply]
  have hσ : ∀ ρ : Matrix Unit Unit ℂ, G.map ρ = ρ () () • ∑ b, vecMulVec (ψ b) (star (ψ b)) := by
    intro ρ
    have h : ρ = ρ () () • 1 := by
      ext x y
      simp
    conv_lhs => rw [h]
    rw [map_smul, hG]
  have h1 : (∀ b, ψ b ∈ filterSpace C s) ↔
      filterProj C s * (∑ b, vecMulVec (ψ b) (star (ψ b))) * filterProj C s =
        ∑ b, vecMulVec (ψ b) (star (ψ b)) := by
    have h := forall_mul_mul_eq_iff_map_eq (P := (1 : Matrix Unit Unit ℂ))
      (filterProj_isHermitian C s) (filterProj_mul_self C s) G
    simp only [Matrix.mul_one, Matrix.one_mul, conjTranspose_one, hσ, Matrix.mul_smul,
      Matrix.smul_mul] at h
    have h' : ∀ b, filterProj C s * G.op b = G.op b ↔ ψ b ∈ filterSpace C s := by
      intro b
      rw [← filterProj_mulVec_eq_self_iff]
      change filterProj C s * replicateCol Unit (ψ b) = replicateCol Unit (ψ b) ↔ _
      rw [← replicateCol_mulVec, replicateCol_inj]
    refine (forall_congr' fun b => (h' b).symm).trans (h.trans ⟨fun h2 => ?_, fun h2 ρ => ?_⟩)
    · simpa using h2 1
    · rw [h2]
  have hmap : D.dec.map (∑ b, vecMulVec (ψ b) (star (ψ b))) =
      ∑ x : Bt × D.dec.Index, vecMulVec (D.dec.op x.2 *ᵥ ψ x.1) (star (D.dec.op x.2 *ᵥ ψ x.1)) := by
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [KrausFamily.map_apply]
    exact Finset.sum_congr rfl fun k _ => (vecMulVec_mulVec_star _ _).symm
  have h2 : (∀ b k, ∃ c : ℂ, D.dec.op k *ᵥ ψ b = c • v) ↔
      D.dec.map (∑ b, vecMulVec (ψ b) (star (ψ b))) = vecMulVec v (star v) := by
    constructor
    · intro h
      choose c hc using h
      have h3 : D.dec.map (∑ b, vecMulVec (ψ b) (star (ψ b))) =
          (∑ x : Bt × D.dec.Index, c x.1 x.2 * star (c x.1 x.2)) • vecMulVec v (star v) := by
        rw [hmap, Finset.sum_smul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hc, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
      have h4 := congrArg Matrix.trace h3
      rw [KrausFamily.trace_map D.isTP, trace_sum, trace_smul] at h4
      simp only [trace_vecMulVec, dotProduct_comm _ (star _), hψ, hv, smul_eq_mul, mul_one] at h4
      rw [h3, ← h4, one_smul]
    · intro h b k
      rw [hmap, ← one_smul ℂ (vecMulVec v (star v))] at h
      exact exists_smul_of_sum_vecMulVec_eq h (b, k)
  constructor
  · intro h hs
    exact ⟨h1.mp fun b => (h b).ppp hs, h2.mp fun b => (h b).pcp hs⟩
  · intro h b
    exact ⟨fun hs => h1.mpr (h hs).1 b, fun hs => h2.mpr (h hs).2 b⟩

/-- A state with corrupted codewords as its range splits according to the outcomes `o` of an
ideal measurement `Pl` after the decoder: `Y o` is again filtered, the `Y o` add up to the state,
and decoding `Y o` is decoding followed by `Pl o`. -/
theorem exists_split_filterProj {r : ℕ} (hr : r ≤ t) {O : Type*} [Fintype O]
    {Pl : O → Matrix L L ℂ} (hsum : ∑ o, Pl o = 1) :
    ∃ Y : O → Matrix (∀ i, X i) (∀ i, X i) ℂ, (∀ o v, Y o *ᵥ v ∈ filterSpace C r) ∧
      ∑ o, Y o = filterProj C r ∧
      ∀ o j, D.dec.op j * Y o = Pl o * (D.dec.op j * filterProj C r) := by
  have hmem := mem_span_mul_enc_mul (Uenc := D.enc.toMatrix) (W := siteErrors X r)
    (P := filterProj C r) fun v => filterSpace_eq_errorRange D.enc r ▸ filterProj_mulVec_mem C r v
  have key : ∀ Z ∈ Submodule.span ℂ {Z : Matrix (∀ i, X i) (∀ i, X i) ℂ |
      ∃ F ∈ siteErrors X r, ∃ R : Matrix L (∀ i, X i) ℂ, Z = F * D.enc.toMatrix * R},
      ∃ Y : O → Matrix (∀ i, X i) (∀ i, X i) ℂ, (∀ o v, Y o *ᵥ v ∈ filterSpace C r) ∧
        ∑ o, Y o = Z ∧ ∀ o j, D.dec.op j * Y o = Pl o * (D.dec.op j * Z) := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨F, hF, R, rfl⟩ := hZ
      refine ⟨fun o => F * D.enc.toMatrix * (Pl o * R), fun o v => ?_, ?_, fun o j => ?_⟩
      · rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact mulVec_mem_filterSpace hF (D.enc.mulVec_mem _)
      · rw [← Matrix.mul_sum, ← Matrix.sum_mul, hsum, Matrix.one_mul]
      · obtain ⟨c, hc⟩ := D.exists_scalar_of_le hr hF j
        have e1 : ∀ R' : Matrix L (∀ i, X i) ℂ,
            D.dec.op j * (F * D.enc.toMatrix * R') = c • R' := by
          intro R'
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.one_mul]
        rw [e1, e1, Matrix.mul_smul]
    | zero => exact ⟨0, fun o v => by simp, by simp, fun o j => by simp⟩
    | add Z Z' _ _ hZ hZ' =>
      obtain ⟨Y, h1, h2, h3⟩ := hZ
      obtain ⟨Y', h1', h2', h3'⟩ := hZ'
      refine ⟨Y + Y', fun o v => ?_, ?_, fun o j => ?_⟩
      · rw [Pi.add_apply, add_mulVec]
        exact Submodule.add_mem _ (h1 o v) (h1' o v)
      · simp only [Pi.add_apply, Finset.sum_add_distrib, h2, h2']
      · simp only [Pi.add_apply, Matrix.mul_add, h3, h3']
    | smul c Z _ hZ =>
      obtain ⟨Y, h1, h2, h3⟩ := hZ
      refine ⟨c • Y, fun o v => ?_, ?_, fun o j => ?_⟩
      · rw [Pi.smul_apply, smul_mulVec]
        exact Submodule.smul_mem _ c (h1 o v)
      · simp only [Pi.smul_apply, ← Finset.smul_sum, h2]
      · simp only [Pi.smul_apply, Matrix.mul_smul, h3]
  exact key _ hmem

/-- **Definition 10.15 as printed.** Let the branch `b` of a trace-preserving measurement gadget
`G` with `s` faults report the outcome `out b`, and let `Pl o` be the projectors of the ideal
measurement of the logical system. Every branch satisfies `IsFTMeas` exactly when, whenever
`r + s ≤ t`, eq. (10.21) holds: after the `r`-filter the gadget reports each outcome `o` with the
weight that the ideal measurement of the ideally decoded state gives to `o`. -/
theorem isFTMeas_iff_map {R : Type} [Fintype R] {G : KrausFamily (∀ i, X i) R}
    (hG : G.IsTP) {O : Type*} [Fintype O] [DecidableEq O] (out : G.Index → O)
    {Pl : O → Matrix L L ℂ} (hPl : ∀ o, (Pl o).IsHermitian)
    (hmul : ∀ o o', Pl o * Pl o' = if o = o' then Pl o else 0) (hsum : ∑ o, Pl o = 1) (s : ℕ) :
    (∀ b, D.IsFTMeas (Pl (out b)) (G.op b) s) ↔ ∀ r, r + s ≤ t → ∀ o ρ,
      ∑ b with out b = o,
          (G.op b * (filterProj C r * ρ * filterProj C r) * (G.op b)ᴴ).trace =
        (Pl o * D.dec.map (filterProj C r * ρ * filterProj C r)).trace := by
  constructor
  · intro h r hr o ρ
    obtain ⟨Y, hY1, hY2, hY3⟩ := D.exists_split_filterProj (r := r) (by omega) hsum
    have hzero : ∀ b o', out b ≠ o' → G.op b * Y o' = 0 := by
      intro b o' hne
      refine Matrix.mulVec_injective <| funext <| fun v => ?_
      rw [zero_mulVec, ← mulVec_mulVec]
      refine h b r hr _ (hY1 o' v) fun k => ?_
      rw [mulVec_mulVec v, hY3, mulVec_mulVec, ← Matrix.mul_assoc, hmul, ite_eq_right hne,
        Matrix.zero_mul, zero_mulVec]
    have hb : ∀ b, G.op b * filterProj C r = G.op b * Y (out b) := by
      intro b
      rw [← hY2, Matrix.mul_sum]
      exact Finset.sum_eq_single _ (fun o' _ ho' => hzero b o' (Ne.symm ho'))
        fun hn => absurd (Finset.mem_univ _) hn
    have hP := (filterProj_isHermitian C r).eq
    calc ∑ b with out b = o, (G.op b * (filterProj C r * ρ * filterProj C r) * (G.op b)ᴴ).trace
        = ∑ b with out b = o, (G.op b * (Y o * ρ * (Y o)ᴴ) * (G.op b)ᴴ).trace := by
          refine Finset.sum_congr rfl fun b hbo => ?_
          have h1 : ∀ M : Matrix (∀ i, X i) (∀ i, X i) ℂ,
              G.op b * (M * ρ * Mᴴ) * (G.op b)ᴴ = (G.op b * M) * ρ * (G.op b * M)ᴴ := by
            intro M
            simp only [conjTranspose_mul, Matrix.mul_assoc]
          have h2 := h1 (filterProj C r)
          rw [hP] at h2
          rw [h2, h1, hb, (Finset.mem_filter.mp hbo).2]
      _ = ∑ b, (G.op b * (Y o * ρ * (Y o)ᴴ) * (G.op b)ᴴ).trace := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with hbo
          · rfl
          · rw [Matrix.mul_assoc (Y o), ← Matrix.mul_assoc _ (Y o), hzero b o hbo,
              Matrix.zero_mul, Matrix.zero_mul, trace_zero]
      _ = (D.dec.map (Y o * ρ * (Y o)ᴴ)).trace := by
          rw [KrausFamily.trace_map D.isTP, ← KrausFamily.trace_map hG, KrausFamily.map_apply,
            trace_sum]
      _ = (Pl o * D.dec.map (filterProj C r * ρ * filterProj C r) * (Pl o)ᴴ).trace := by
          rw [KrausFamily.map_apply, KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
          refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
          have h1 : D.dec.op j * (Y o * ρ * (Y o)ᴴ) * (D.dec.op j)ᴴ =
              (D.dec.op j * Y o) * ρ * (D.dec.op j * Y o)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
          rw [h1, hY3]
          simp only [conjTranspose_mul, Matrix.mul_assoc, hP]
      _ = (Pl o * D.dec.map (filterProj C r * ρ * filterProj C r)).trace := by
          rw [trace_mul_comm, ← Matrix.mul_assoc, (hPl o).eq, hmul, ite_eq_left rfl]
  · intro h b r hr ψ hψ hzero
    have h1 := h r hr (out b) (vecMulVec ψ (star ψ))
    have h2 : filterProj C r * vecMulVec ψ (star ψ) * filterProj C r = vecMulVec ψ (star ψ) := by
      have := vecMulVec_mulVec_star (filterProj C r) ψ
      rw [(filterProj_isHermitian C r).eq, filterProj_mulVec_eq_self_iff.mpr hψ] at this
      exact this.symm
    have h3 : Pl (out b) * D.dec.map (vecMulVec ψ (star ψ)) = 0 := by
      rw [KrausFamily.map_apply, Matrix.mul_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← vecMulVec_mulVec_star, mul_vecMulVec, hzero k, zero_vecMulVec]
    rw [h2, h3, trace_zero] at h1
    simp only [← vecMulVec_mulVec_star, trace_vecMulVec, dotProduct_comm _ (star _)] at h1
    open scoped ComplexOrder in
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
      dotProduct_star_self_nonneg (G.op b' *ᵥ ψ)).mp h1 b (by simp)
    exact star_dotProduct_self_eq_zero.mp h4

/-! ### Gadgets on several blocks and Definition 10.4 -/

section Blocks

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **Eq. (10.14) as printed**, for a trace-preserving gate gadget on any set of blocks: all
branches are correct on the filtered states exactly when `D ∘ G` and `U ∘ D` agree after the
filters. -/
theorem forall_blockDecodeCorrect_iff_map [Nonempty L] {r : B → ℕ} (hr : ∀ a, r a ≤ t)
    {U : Matrix (B → L) (B → L) ℂ} (hU : Uᴴ * U = 1)
    {G : KrausFamily (B → ∀ i, X i) (B → ∀ i, X i)} (hG : G.IsTP) :
    (∀ b, D.BlockDecodeCorrect r U (G.op b)) ↔ ∀ ρ,
      (D.blockDec B).map (G.map (blockFilterProj C r * ρ * blockFilterProj C r)) =
        U * (D.blockDec B).map (blockFilterProj C r * ρ * blockFilterProj C r) * Uᴴ := by
  have h := decodeCorrectWith_iff_map_eq (D.blockDec_isTP (B := B)) (D.blockDec_isTP (B := B))
    (fun _ hE j => D.blockDec_exists_scalar hr hE j)
    (fun v => blockFilterSpace_eq_errorRange (r := r) D.enc ▸ blockFilterProj_mulVec_mem v)
    (fun w hw => blockFilterProj_mulVec_of_mem
      ((blockFilterSpace_eq_errorRange (r := r) D.enc).symm ▸ hw)) hU hG
  rwa [(blockFilterProj_isHermitian (C := C) (r := r)).eq] at h

/-- **Definitions 10.10 and 10.11 as printed for several blocks** (eqs. (10.12) and (10.14) for
two blocks). Every branch of a trace-preserving gate gadget `G` with `s` faults satisfies
`IsFTBlockGate` exactly when, whenever `∑ a, r a + s ≤ t`, the CP map `G` satisfies the GPP and the
GCP with the filters `r a` on the input blocks. -/
theorem isFTBlockGate_iff_map [Nonempty L] {U : Matrix (B → L) (B → L) ℂ} (hU : Uᴴ * U = 1)
    {G : KrausFamily (B → ∀ i, X i) (B → ∀ i, X i)} (hG : G.IsTP) (s : ℕ) :
    (∀ b, D.IsFTBlockGate U (G.op b) s) ↔ ∀ r : B → ℕ, ∑ a, r a + s ≤ t →
      (∀ ρ, blockFilterProj C (fun _ => ∑ a, r a + s) *
          G.map (blockFilterProj C r * ρ * blockFilterProj C r) *
          blockFilterProj C (fun _ => ∑ a, r a + s) =
        G.map (blockFilterProj C r * ρ * blockFilterProj C r)) ∧
      ∀ ρ, (D.blockDec B).map (G.map (blockFilterProj C r * ρ * blockFilterProj C r)) =
        U * (D.blockDec B).map (blockFilterProj C r * ρ * blockFilterProj C r) * Uᴴ := by
  have hle : ∀ r : B → ℕ, ∑ a, r a + s ≤ t → ∀ a, r a ≤ t := fun r hr a =>
    (Finset.single_le_sum (fun a _ => Nat.zero_le (r a)) (Finset.mem_univ a)).trans (by omega)
  have hgpp : ∀ r r' : B → ℕ, (∀ b, MapsBlockFilter C r r' (G.op b)) ↔ ∀ ρ,
      blockFilterProj C r' * G.map (blockFilterProj C r * ρ * blockFilterProj C r) *
        blockFilterProj C r' = G.map (blockFilterProj C r * ρ * blockFilterProj C r) := by
    intro r r'
    have h := forall_mul_mul_eq_iff_map_eq (P := blockFilterProj C r)
      (blockFilterProj_isHermitian (C := C) (r := r')) blockFilterProj_mul_self G
    rw [(blockFilterProj_isHermitian (C := C) (r := r)).eq] at h
    rw [← h]
    exact forall_congr' fun b => mapsBlockFilter_iff_blockFilterProj
  constructor
  · intro h r hr
    exact ⟨(hgpp r _).mp fun b => (h b).gpp r hr,
      (D.forall_blockDecodeCorrect_iff_map (hle r hr) hU hG).mp fun b => (h b).gcp r hr⟩
  · intro h b
    exact ⟨fun r hr => (hgpp r _).mpr (h r hr).1 b, fun r hr =>
      (D.forall_blockDecodeCorrect_iff_map (hle r hr) hU hG).mpr (h r hr).2 b⟩

/-- **The ideal decoders of the blocks decode** the encoded blocks exactly. -/
theorem blockDec_map_blockEnc [Nonempty L] (ρ : Matrix (B → L) (B → L) ℂ) :
    (D.blockDec B).map (blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ) = ρ := by
  obtain ⟨x₀⟩ := ‹Nonempty L›
  have h0 : (1 : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) ∈ blockErrors X (fun _ : B => t) := by
    have h := piKron_mem_blockErrors (X := X) (r := fun _ : B => t) (E := fun _ => 1)
      fun _ => one_mem_siteErrors t
    rwa [Matrix.piKron_one] at h
  choose a ha using D.blockDec_exists_scalar (B := B) (fun _ => le_refl t) h0
  have ha' : ∀ j, (D.blockDec B).op j * blockEnc D.enc B = a j • 1 := fun j => by
    simpa using ha j
  have h1 := (D.blockDec B).map_mul_mul_conjTranspose_eq_smul ha ρ
  rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at h1
  have h := (D.blockDec_isTP (B := B)).conjTranspose_mul_mul_eq_sum 1 1
    (blockEnc D.enc B) (blockEnc D.enc B)
  simp only [conjTranspose_one, Matrix.mul_one, blockEnc_isometry, ha', conjTranspose_smul,
    Matrix.mul_smul, smul_smul] at h
  have h2 := congrFun (congrFun h fun _ => x₀) fun _ => x₀
  simp only [Matrix.one_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_one] at h2
  rw [h1, ← h2, one_smul]

/-- **Definition 10.4: a gadget for a location**, with the code `C` (Gottesman, p. 162). The
location takes the logical systems of the blocks `B` to those of the blocks `B'` and reports a
classical outcome `o`; the outcome `o` has the CP map `𝓛 o`. The circuit of the gadget has the
CP map `G o` for the same outcome. It is a gadget for the location if encoding, the circuit and
decoding, all without errors, give the location: `D ∘ G ∘ E = 𝓛`, eq. (10.5). A gate has `B' = B`
and one outcome, a preparation has no input block, and a measurement has no output block. -/
def IsGadgetFor {B' : Type} [Fintype B'] [DecidableEq B'] {O : Type*}
    (𝓛 : O → KrausFamily (B → L) (B' → L))
    (G : O → KrausFamily (B → ∀ i, X i) (B' → ∀ i, X i)) : Prop :=
  ∀ o ρ, (D.blockDec B').map ((G o).map (blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ)) =
    (𝓛 o).map ρ

/-- **A fault-tolerant gate gadget without faults is a gadget for its gate:** if every branch of a
trace-preserving `G` satisfies the GPP and the GCP for `U` with no faults, then `D ∘ G ∘ E = U`. -/
theorem isGadgetFor_of_isFTBlockGate [Nonempty L] {U : Matrix (B → L) (B → L) ℂ} (hU : Uᴴ * U = 1)
    {G : KrausFamily (B → ∀ i, X i) (B → ∀ i, X i)} (hG : G.IsTP)
    (h : ∀ b, D.IsFTBlockGate U (G.op b) 0) :
    D.IsGadgetFor (fun _ : Unit => KrausFamily.single U) fun _ => G := by
  intro _ ρ
  have h1 := ((D.isFTBlockGate_iff_map hU hG 0).mp h (fun _ => 0) (by simp)).2
    (blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ)
  have h2 : blockFilterProj C (fun _ : B => 0) * blockEnc D.enc B = blockEnc D.enc B := by
    refine Matrix.mulVec_injective <| funext <| fun x => ?_
    rw [← mulVec_mulVec]
    exact blockFilterProj_mulVec_of_mem
      (tensorCode_le_blockFilterSpace (blockEnc_mulVec_mem_tensorCode D.enc x))
  have h3 : blockFilterProj C (fun _ : B => 0) * (blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ) *
      blockFilterProj C (fun _ : B => 0) = blockEnc D.enc B * ρ * (blockEnc D.enc B)ᴴ := by
    have h4 := congrArg conjTranspose h2
    rw [conjTranspose_mul, (blockFilterProj_isHermitian (C := C)).eq] at h4
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ (blockEnc D.enc B)ᴴ, h4, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h2]
  rw [h3, blockDec_map_blockEnc] at h1
  rw [h1, KrausFamily.map_single]

end Blocks

end IdealDecoder

end Printed

end QCode

/-! ### Theorem 10.3 for the correctness properties -/

namespace PersistentEnv.SeqGadget

variable {Q E : Type*} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] {m : ℕ}

/-- The gadget circuit `G` read by the output map `o`, for instance the projection onto one
measurement record. -/
def withOut {Y Y' Z : Type*} (G : SeqGadget Q m Z Y) (o : Matrix Y' (Q → F2) ℂ) :
    SeqGadget Q m Z Y' where
  supp := G.supp
  gate := G.gate
  inj := G.inj
  out := o

/-- A circuit of unitary locations with unitary interactions preserves the trace of the system
and the environment, summed over the measurement records `b` read by `out b`. -/
theorem sum_conjTranspose_envEval_mul {Y Y' Z Bt : Type*} [Fintype Y'] [DecidableEq Z]
    [Fintype Bt] (G : SeqGadget Q m Z Y) (hgate : ∀ i, (G.gate i)ᴴ * G.gate i = 1)
    (hinj : G.injᴴ * G.inj = 1) {out : Bt → Matrix Y' (Q → F2) ℂ}
    (hout : ∑ b, (out b)ᴴ * out b = 1) {W : Fin m → Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ}
    (hW : ∀ i, (W i)ᴴ * W i = 1) :
    ∑ b, ((G.withOut (out b)).envEval W)ᴴ * (G.withOut (out b)).envEval W = 1 := by
  set S := stepProd (fun i => G.gate i ⊗ₖ (1 : Matrix E E ℂ)) W with hS
  have hSu : Sᴴ * S = 1 := by
    rw [← star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff', hS, stepProd_apply]
    refine Submonoid.list_prod_mem _ fun M hM => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hM
    refine Submonoid.mul_mem _ (Matrix.mem_unitaryGroup_iff'.mpr (hW _))
      (Matrix.mem_unitaryGroup_iff'.mpr ?_)
    rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, hgate,
      conjTranspose_one, Matrix.one_mul, one_kronecker_one]
  have hb : ∀ b, ((G.withOut (out b)).envEval W)ᴴ * (G.withOut (out b)).envEval W =
        (G.inj ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (Sᴴ * (((out b)ᴴ * out b) ⊗ₖ (1 : Matrix E E ℂ)) * S) *
          (G.inj ⊗ₖ (1 : Matrix E E ℂ)) := by
    intro b
    have h1 : (G.withOut (out b)).envEval W =
        (out b ⊗ₖ (1 : Matrix E E ℂ)) * S * (G.inj ⊗ₖ (1 : Matrix E E ℂ)) := rfl
    have h2 : ((out b)ᴴ * out b) ⊗ₖ (1 : Matrix E E ℂ) =
        (out b ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (out b ⊗ₖ (1 : Matrix E E ℂ)) := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]
    rw [h1, h2]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hk : ∑ b, ((out b)ᴴ * out b) ⊗ₖ (1 : Matrix E E ℂ) = 1 := by
    rw [← one_kronecker_one, ← hout]
    ext x y
    simp [Matrix.sum_apply, Finset.sum_mul]
  simp only [hb]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hk, Matrix.mul_one,
    hSu, Matrix.mul_one, conjTranspose_kronecker, ← mul_kronecker_mul, hinj, conjTranspose_one,
    Matrix.one_mul, one_kronecker_one]

open QCode in
/-- **Theorem 10.3 for the correctness properties, as an equation of CP maps** (GCP for a logical
unitary `U`, ECCP for `U = 1`; Figure 10.4). A gadget has unitary locations and an ancilla
preparation `G.inj`, and is read by `out b` for each measurement record `b`. On the fault path `Φ`
let every Pauli branch be ideal-decoder correct for `U` on the `r`-filtered states. Let an
environment interact with the locations of `Φ` through arbitrary unitaries. Then for every input
`ρ` of the system and the environment, entangled or not, the filtered input, the gadget, the trace
over the environment and the ideal decoder give the ideally decoded filtered input acted on by
`U`. -/
theorem map_partialTraceRight_eq_of_forall_pauli {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}
    {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] (D : IdealDecoder C t L) {r : ℕ}
    (hr : r ≤ t) {U : Matrix L L ℂ} (hU : Uᴴ * U = 1) {Bt Y : Type*} [Fintype Bt]
    (G : SeqGadget Q m (∀ i, X i) Y) (hgate : ∀ i, (G.gate i)ᴴ * G.gate i = 1)
    (hinj : G.injᴴ * G.inj = 1) {out : Bt → Matrix (∀ i, X i) (Q → F2) ℂ}
    (hout : ∑ b, (out b)ᴴ * out b = 1) {Φ : Finset (Fin m)}
    (h : ∀ b P, (G.withOut (out b)).toLocGadget.IsPauliFault Φ P →
      D.DecodeCorrect r U ((G.withOut (out b)).toLocGadget.pauliBranch P))
    {W : Fin m → Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ} (hW : ∀ i, W i ∈ G.interactions Φ i)
    (hWu : ∀ i, (W i)ᴴ * W i = 1) (ρ : Matrix ((∀ i, X i) × E) ((∀ i, X i) × E) ℂ) :
    D.dec.map (∑ b, partialTraceRight ((G.withOut (out b)).envEval W *
        ((filterProj C r ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (filterProj C r ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
        ((G.withOut (out b)).envEval W)ᴴ)) =
      U * D.dec.map (filterProj C r * partialTraceRight ρ * (filterProj C r)ᴴ) * Uᴴ := by
  have hiso := G.sum_conjTranspose_envEval_mul hgate hinj hout hWu
  have hblock : ∀ b e e', DecodeCorrectWith D.dec (filterProj C r) D.dec U
      (envBlock ((G.withOut (out b)).envEval W) e e') := fun b e e' =>
    (G.withOut (out b)).envBlock_mem_of_forall_pauli
      (Sp := decodeCorrectSpace D.dec (filterProj C r) D.dec U) (h b) hW e e'
  generalize hK : (fun b => (G.withOut (out b)).envEval W) = K at *
  have hK' : ∀ b, (G.withOut (out b)).envEval W = K b := fun b => congrFun hK b
  simp only [hK'] at hiso hblock ⊢
  exact DecodeCorrectWith.map_partialTraceRight_eq D.isTP D.isTP
    (fun _ hE j => D.exists_scalar_of_le hr hE j)
    (fun v => filterSpace_eq_errorRange D.enc r ▸ filterProj_mulVec_mem C r v)
    (fun w hw => filterProj_mulVec_eq_self_iff.mpr (filterSpace_eq_errorRange D.enc r ▸ hw)) hU
    hiso hblock ρ

end PersistentEnv.SeqGadget
