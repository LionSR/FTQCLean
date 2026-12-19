/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitFT
import FTQCLean.FT.ExRec.HilbertProtocolSim
import FTQCLean.FT.Generic.CompileRect

/-!
# Fault-tolerant kits from the gadget properties of Definition 10.5

The fault-tolerance properties of a kit are stated in decoded coordinates of a block code. When
the block code is a \*-decoder of an ideal decoder of a code, they follow from the properties
of Chapter 10 for the Kraus operators of the gadgets: the ECRP and ECCP of every Kraus operator
of the EC gadget, and the GPP and GCP on the blocks of every Kraus operator of the gadget of a
shape whose instrument is one unitary.

## Main statements

* `Kit.ecFT_of_isFTEC`: the EC gadget, from `QCode.IdealDecoder.IsFTEC`.
* `Kit.gadIdeal_of_kraus`: a trace-preserving family whose operators act on filtered inputs as
  the Kraus operator of the outcome of their branch acts as an ideal instrument.
* `Kit.gadFTAt_of_isFTBlockGate`: the gadget of a gate, from
  `QCode.IdealDecoder.IsFTBlockGate`.
* `Kit.sum_conjTranspose_gdec_mul`: the operators of a gadget in decoded coordinates of its
  blocks form a trace-preserving family when the operators do.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10, 10.11, 10.17, 10.18, eqs. (10.12), (10.14),
Theorem 10.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-- **The gadget hypothesis from correctness of every Kraus operator** (Gottesman,
Definitions 10.10–10.15 at the level of Kraus operators): a trace-preserving family whose
operators act, on the inputs passing a filter `Fi`, as the Kraus operator of the outcome of
their branch times a syndrome operator, with outputs passing `Fo`, acts as an ideal instrument
in the sense of `Kit.GadIdeal`. -/
theorem gadIdeal_of_kraus {L S O Ov I X : Type} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Fintype O] [Fintype I] [DecidableEq X]
    {g : O → Matrix L L ℂ} (hg : (KFam.mk O g).IsProj) (vis : O → Ov) {Fi Fo : Matrix S S ℂ}
    (hFi : Fi.IsHermitian) (hFF : Fi * Fi = Fi) {G : I → Matrix (L × S) (L × S) ℂ}
    {gbr : I → X} {lab : X → O} (htp : ∑ i, (G i)ᴴ * G i = 1) (A : I → Matrix S S ℂ)
    (hA : ∀ i, G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi) = g (lab (gbr i)) ⊗ₖ A i)
    (hout : ∀ i, ((1 : Matrix L L ℂ) ⊗ₖ Fo) * (G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) =
      G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) :
    GadIdeal g vis Fi Fo G gbr fun x => vis (lab x) := by
  classical
  set Q := (1 : Matrix L L ℂ) ⊗ₖ Fi with hQdef
  have hQ : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hFi.eq]
  have hQQ : Q * Q = Q := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hFF]
  have hW : ∀ i, G i * Q = g (lab (gbr i)) ⊗ₖ (A i * Fi) := fun i => by
    rw [← hQQ, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.mul_one]
  have hfib : ∀ a, ∑ i with lab (gbr i) = a, (A i * Fi)ᴴ * (A i * Fi) = Fi := by
    intro a
    have hsum : ∑ i, ((g (lab (gbr i)))ᴴ * g (lab (gbr i))) ⊗ₖ
        ((A i * Fi)ᴴ * (A i * Fi)) = Q := by
      have h1 : Q * (∑ i, (G i)ᴴ * G i) * Q = Q := by
        rw [htp, Matrix.mul_one, hQQ]
      rw [Matrix.mul_sum, Matrix.sum_mul] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : Q * ((G i)ᴴ * G i) * Q = (G i * Q)ᴴ * (G i * Q) := by
        rw [conjTranspose_mul, hQ.eq]
        simp only [Matrix.mul_assoc]
      rw [e, hW, conjTranspose_kronecker, ← mul_kronecker_mul]
    have hs : ∑ a, ((g a)ᴴ * g a) ⊗ₖ
        (∑ i with lab (gbr i) = a, (A i * Fi)ᴴ * (A i * Fi)) = Q := by
      rw [← hsum, ← Finset.sum_fiberwise univ fun i => lab (gbr i)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [HilbertExRec.kronecker_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    exact hg.eq_of_sum_kronecker (G := ⟨O, g⟩) hs a
  have hz : ∀ a, g a ⊗ₖ (1 - Fi) * Q = 0 := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hFF, sub_self,
      kronecker_zero]
  refine ⟨hout, I ⊕ O, inferInstance, inferInstance,
    Sum.elim (fun i => G i * Q) fun a => g a ⊗ₖ (1 - Fi),
    Sum.elim (fun i => lab (gbr i)) id, Sum.elim (fun i => some (gbr i)) fun _ => none,
    ⟨Sum.elim (fun i => A i * Fi) fun _ => 1 - Fi, fun k => ?_, fun a => ?_⟩,
    fun k => ?_, fun k hk => ?_, fun k x hk => ?_, fun x σ h1 h2 => ?_⟩
  · rcases k with i | a
    · exact hW i
    · rfl
  · rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    have h1 := hfib a
    rw [Finset.sum_filter] at h1
    have h2 : ∀ a' : O, ∑ b : O, (if b = a' then (1 - Fi)ᴴ * (1 - Fi) else 0) = 1 - Fi := by
      intro a'
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [conjTranspose_sub, conjTranspose_one, hFi.eq, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hFF, sub_self, sub_zero]
    have h3 : Fi + (1 - Fi) = (1 : Matrix S S ℂ) := by abel
    refine (congrArg₂ (· + ·) ?_ ?_).trans h3
    · convert h1 using 1
      exact Finset.sum_congr rfl fun x _ => by congr
    · convert h2 a using 1
      exact Finset.sum_congr rfl fun x _ => by congr
  · rcases k with i | a
    · change (1 ⊗ₖ Fo) * (G i * Q * Q) = G i * Q * Q
      rw [Matrix.mul_assoc (G i), hQQ, hout]
    · change (1 ⊗ₖ Fo) * (g a ⊗ₖ (1 - Fi) * Q) = g a ⊗ₖ (1 - Fi) * Q
      rw [hz, Matrix.mul_zero]
  · rcases k with i | a
    · simp at hk
    · exact hz a
  · rcases k with i | a
    · simp only [Sum.elim_inl, Option.some.injEq] at hk
      rw [← hk]
      rfl
    · simp at hk
  · have h2' : σ * Q = σ := by
      have := congrArg conjTranspose h1
      rwa [conjTranspose_mul, hQ.eq, h2.eq] at this
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false, Finset.sum_const_zero,
      add_zero, Option.some.injEq]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [mul_mul_conjTranspose_eq_of_filter hQ h1 h2' (G i)]

/-- **An operator on `(L × S) × R` whose environment slices are `U` times operators on `S`**,
regrouped as an operator on `L × (S × R)`, is `U` times an operator on `S × R`. -/
theorem submatrix_prodAssoc_eq_kronecker {L S R : Type} {U : Matrix L L ℂ}
    {M : Matrix ((L × S) × R) ((L × S) × R) ℂ} {Y : R → R → Matrix S S ℂ}
    (h : ∀ u u', EnvSlice.esl u u' M = U ⊗ₖ Y u u') :
    M.submatrix (Equiv.prodAssoc L S R).symm (Equiv.prodAssoc L S R).symm =
      U ⊗ₖ Matrix.of fun x y : S × R => Y x.2 y.2 x.1 y.1 := by
  ext ⟨l, k, u⟩ ⟨l', k', u'⟩
  exact congrFun (congrFun (h u u') (l, k)) (l', k')

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A W Sc Rb)

section Decoded

variable {a : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- **Conjugation by the decoder of the blocks of a gadget** is conjugation by the product
\*-decoder of the code, the systems of the blocks grouped block by block. -/
theorem gd_mul_mul_conjTranspose_gd (M : Matrix (Fin a × W → Lb) (Fin a × W → Lb) ℂ) :
    gd K.code (Equiv.refl (Fin a × W)) * M * (gd K.code (Equiv.refl (Fin a × W)))ᴴ =
      K.code.gDec (Fin a) *
          M.submatrix (Equiv.curry (Fin a) W Lb).symm (Equiv.curry (Fin a) W Lb).symm *
        (K.code.gDec (Fin a))ᴴ := by
  set c := cur (Equiv.refl (Fin a × W)) Lb
  have hM : M = (M.submatrix c c).submatrix c.symm c.symm := by
    simp [submatrix_submatrix]
  rw [gd, conjTranspose_submatrix]
  conv_lhs => rw [hM]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  rfl

/-- The decoder of the blocks of a gadget is unitary. -/
theorem gd_mul_conjTranspose_gd :
    gd K.code (Equiv.refl (Fin a × W)) * (gd K.code (Equiv.refl (Fin a × W)))ᴴ = 1 := by
  have h := K.gd_mul_mul_conjTranspose_gd (a := a) 1
  rw [Matrix.mul_one, submatrix_one_equiv, Matrix.mul_one, BlockCode.gDec_unitary] at h
  exact h

/-- The decoder of the blocks of a gadget is an isometry. -/
theorem conjTranspose_gd_mul_gd :
    (gd K.code (Equiv.refl (Fin a × W)))ᴴ * gd K.code (Equiv.refl (Fin a × W)) = 1 := by
  have h := conjTranspose_gd_mul_mul_gd K.code (Equiv.refl (Fin a × W)) 1
  rw [Matrix.mul_one, Matrix.mul_one, BlockCode.gDec_isometry, submatrix_one_equiv] at h
  exact h

/-- **An environment slice of an operator of a gadget, conjugated by the decoder of its
blocks**, is the slice conjugated by the product \*-decoder of the code. -/
theorem esl_gd_conj (u u' : R)
    (N : Matrix ((Fin a × W → Lb) × R) ((Fin a × W → Lb) × R) ℂ) :
    EnvSlice.esl u u' ((gd K.code (Equiv.refl (Fin a × W)) ⊗ₖ (1 : Matrix R R ℂ)) * N *
        (gd K.code (Equiv.refl (Fin a × W)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      K.code.gDec (Fin a) * (EnvSlice.esl u u' N).submatrix (Equiv.curry (Fin a) W Lb).symm
          (Equiv.curry (Fin a) W Lb).symm * (K.code.gDec (Fin a))ᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one, EnvSlice.esl_mul_kron_one,
    EnvSlice.esl_kron_one_mul, gd_mul_mul_conjTranspose_gd]

/-- The decoder of the blocks of a gadget, with the identity on the environment, is unitary. -/
theorem gd_kronecker_one_mul_conjTranspose :
    (gd K.code (Equiv.refl (Fin a × W)) ⊗ₖ (1 : Matrix R R ℂ)) *
      (gd K.code (Equiv.refl (Fin a × W)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, gd_mul_conjTranspose_gd,
    Matrix.one_mul, one_kronecker_one]

/-- The decoder of the blocks of a gadget, with the identity on the environment, is an
isometry. -/
theorem conjTranspose_gd_kronecker_one_mul :
    (gd K.code (Equiv.refl (Fin a × W)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ *
      (gd K.code (Equiv.refl (Fin a × W)) ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, conjTranspose_gd_mul_gd,
    Matrix.one_mul, one_kronecker_one]

/-- Decoding the operators of a gadget commutes with the adjoint. -/
theorem conjTranspose_gdec (N : Matrix ((Fin a × W → Lb) × R) ((Fin a × W → Lb) × R) ℂ) :
    (K.gdec N)ᴴ = K.gdec Nᴴ := by
  simp only [gdec, conjTranspose_submatrix, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Decoding the operators of a gadget is multiplicative. -/
theorem gdec_mul (N N' : Matrix ((Fin a × W → Lb) × R) ((Fin a × W → Lb) × R) ℂ) :
    K.gdec (N * N') = K.gdec N * K.gdec N' := by
  rw [gdec, gdec, gdec, submatrix_mul_equiv]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (gd K.code (Equiv.refl (Fin a × W)) ⊗ₖ (1 : Matrix R R ℂ)),
    conjTranspose_gd_kronecker_one_mul, Matrix.one_mul]

/-- Decoding the operators of a gadget is unital. -/
theorem gdec_one :
    K.gdec (1 : Matrix ((Fin a × W → Lb) × R) ((Fin a × W → Lb) × R) ℂ) = 1 := by
  rw [gdec, Matrix.mul_one, gd_kronecker_one_mul_conjTranspose, submatrix_one_equiv]

/-- **Decoding keeps a trace-preserving family of operators of a gadget trace preserving.** -/
theorem sum_conjTranspose_gdec_mul {I : Type} [Fintype I]
    (N : I → Matrix ((Fin a × W → Lb) × R) ((Fin a × W → Lb) × R) ℂ)
    (h : ∑ i, (N i)ᴴ * N i = 1) : ∑ i, (K.gdec (N i))ᴴ * K.gdec (N i) = 1 := by
  simp only [conjTranspose_gdec, ← gdec_mul]
  have hs : ∑ i, K.gdec ((N i)ᴴ * N i) = K.gdec (∑ i, (N i)ᴴ * N i) := by
    ext x y
    simp only [gdec, Matrix.sum_apply, submatrix_apply, Matrix.mul_sum, Matrix.sum_mul]
  rw [hs, h, gdec_one]

end Decoded

variable [Inhabited Lb] {Cq : QCode (W → Lb)} {t : ℕ} {D : QCode.IdealDecoder Cq t Lb}

/-- **The EC gadget of a kit is fault tolerant when its Kraus operators satisfy the ECRP and
ECCP** (Gottesman, Definitions 10.17, 10.18, Theorem 10.1): if the block code of the kit is a
\*-decoder of the ideal decoder `D` and, in every realization of the EC gadget alone with
locations acting on their systems and the environment, every environment slice of every Kraus
operator of the gadget satisfies the ECRP and ECCP with as many faults as faulty locations,
the EC gadget is fault tolerant. -/
theorem ecFT_of_isFTEC (hQ : K.code.IsStarDecoderOf D)
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ne + 2))}
      (r : K.ecC.ViewRealization R F),
      (∀ i m k, RegLocal (r.op i (K.ecC.gate i m) k) (K.ec.blk i)) →
      ∀ (u u' : R) (s : Sc) (p : r.PIdx (List.finRange (K.ne + 2))),
        D.IsFTEC (EnvSlice.esl u u' (r.pOp (List.finRange (K.ne + 2)) s p)) #F) :
    K.ECFT t :=
  fun r hr e₀ s p => BlockCode.isECb_envExt K.code e₀ fun u u' =>
    hQ.isECb_of_isFTEC (h r hr u u' s p)

/-- **The gadget of a gate is fault tolerant when its Kraus operators satisfy the GPP and GCP
on its blocks** (Gottesman, Definitions 10.10, 10.11 with eqs. (10.12), (10.14),
Theorem 10.1): for a shape with one outcome, if the block code of the kit is a \*-decoder of
the ideal decoder `D` and, in every realization of the gadget alone with locations acting on
their systems and the environment, every environment slice of every Kraus operator of the
gadget satisfies the GPP and GCP for the unitary of the shape with as many faults as faulty
locations, the gadget is fault tolerant. -/
theorem gadFTAt_of_isFTBlockGate (hQ : K.code.IsStarDecoderOf D) (σ : A.Sh) (p : A.P σ)
    [Unique (A.O σ)]
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))}
      (r : (K.gadC σ p).ViewRealization R F),
      (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
      ∀ (u u' : R) (s : Fin (A.ar σ) → Sc) (pth : r.PIdx (List.finRange (K.ng σ + 2))),
        D.IsFTBlockGate (A.gate σ p default)
          ((EnvSlice.esl u u' (r.pOp (List.finRange (K.ng σ + 2)) s pth)).submatrix
            (Equiv.curry (Fin (A.ar σ)) W Lb).symm (Equiv.curry (Fin (A.ar σ)) W Lb).symm)
          #F) :
    K.GadFTAt t σ p := by
  classical
  intro R _ _ F r hloc s ρ hρ
  have : Subsingleton (A.Ov σ) := ⟨fun v v' => by
    rw [← A.vis_rep σ v, ← A.vis_rep σ v', Subsingleton.elim (A.rep σ v) (A.rep σ v')]⟩
  have hlab : (fun o => K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o)) =
      fun _ => A.vis σ default := funext fun _ => Subsingleton.elim _ _
  rw [hlab]
  set α := (Equiv.prodAssoc (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Rb) R).symm
  set V := gd K.code (Equiv.refl (Fin (A.ar σ) × W)) ⊗ₖ (1 : Matrix R R ℂ)
  set N := fun pth => r.pOp (List.finRange (K.ng σ + 2)) s pth
  set Pin := (1 : Matrix (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) ℂ) ⊗ₖ
    K.code.gFilt (univ : Finset (Fin (A.ar σ))) ρ
  set Pout := (1 : Matrix (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) ℂ) ⊗ₖ
    K.code.gFilt (univ : Finset (Fin (A.ar σ))) (fun _ => ∑ c, ρ c + #F)
  have hG : ∀ pth (u u' : R), K.code.IsGaMB t univ (A.gate σ p default)
      ((EnvSlice.esl u u' (N pth)).submatrix (Equiv.curry (Fin (A.ar σ)) W Lb).symm
        (Equiv.curry (Fin (A.ar σ)) W Lb).symm) #F :=
    fun pth u u' => hQ.isGaMB_of_isFTBlockGate (h r hloc u u' s pth)
  have hgdec : ∀ pth, K.gdec (N pth) = (V * N pth * Vᴴ).submatrix α α := fun _ => rfl
  have hPin : (1 : Matrix (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) ℂ) ⊗ₖ
      (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ)) =
      (Pin ⊗ₖ (1 : Matrix R R ℂ)).submatrix α α :=
    (kronecker_assoc' _ _ _).symm
  have hPout : (1 : Matrix (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) ℂ) ⊗ₖ
      (K.code.gFilt univ (fun _ => ∑ c, ρ c + #F) ⊗ₖ (1 : Matrix R R ℂ)) =
      (Pout ⊗ₖ (1 : Matrix R R ℂ)).submatrix α α :=
    (kronecker_assoc' _ _ _).symm
  have hc : ∀ pth (u u' : R), ∃ Y, EnvSlice.esl u u' (V * N pth * Vᴴ * (Pin ⊗ₖ 1)) =
      A.gate σ p default ⊗ₖ Y := fun pth u u' => by
    rw [EnvSlice.esl_mul_kron_one, esl_gd_conj]
    exact (hG pth u u').gcp ρ hρ
  choose Y hY using hc
  refine gadIdeal_of_kraus (A.gate_proj σ p) (A.vis σ) (lab := fun _ => default) ?_ ?_
    (K.sum_conjTranspose_gdec_mul N (r.sum_pOp_conjTranspose_mul _ s))
    (fun pth => Matrix.of fun x y => Y pth x.2 y.2 x.1 y.1) (fun pth => ?_) (fun pth => ?_)
  · rw [IsHermitian, conjTranspose_kronecker, (K.code.gFilt_isHermitian _ _).eq,
      conjTranspose_one]
  · rw [← mul_kronecker_mul, K.code.gFilt_mul_self, Matrix.one_mul]
  · rw [hgdec, hPin, submatrix_mul_equiv]
    exact submatrix_prodAssoc_eq_kronecker (hY pth)
  · rw [hgdec, hPin, hPout, submatrix_mul_equiv, submatrix_mul_equiv]
    refine congrArg (fun M => M.submatrix α α) (EnvSlice.esl_ext fun u u' => ?_)
    rw [EnvSlice.esl_kron_one_mul, EnvSlice.esl_mul_kron_one, esl_gd_conj, ← Matrix.mul_assoc]
    exact (hG pth u u').gpp ρ hρ

end Kit

end HilbertMB
