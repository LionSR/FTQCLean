/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentInputLift

/-!
# Lemma 15.7 in operator form for Clifford circuits on encoded non-stabilizer inputs

`FTQCLean.FT.Tower.CoherentInputLift` pushes logical Pauli frames through the Steane tower on
encoded inputs (`MTower.towerI`), avoiding two good fault paths (`QIn.gramI_pmat`). This file
turns that covariance, together with Lemma 14.5 on encoded inputs and the stabilizer formalism of
the ideal circuit, into **Lemma 15.7 in operator form for arbitrary inputs**: the decoded Gram
form of any two good fault runs, as a sesquilinear form in the input, is a constant `κ` times the
ideal one,

  `Gram_r(ξ_Φ(Enc ψ), ξ_Φ'(Enc φ)) = κ ∑_{m ↦ r} ⟨K_m ψ, K_m φ⟩`,

`K_m` the Kraus operators of the ideal circuit `C`, `κ` independent of `ψ`, `φ` and the record
`r`. The junk does not depend on the logical state, whether or not the input is a stabilizer
state.

## The argument

Write `B_r` for the matrix of the decoded Gram form on records `r` (`QIn.gB`) and
`E_r = ∑_{m ↦ r} K_mᴴ K_m` for the ideal one (`QIn.gE`); their Fourier transforms over the records
are `B̂_a = ∑_r χ_a(r) B_r` and `Ê_a = W_a`, the Heisenberg evolution of the character `a`
(`STower.heis_progS`): `0`, or a Hermitian Pauli operator with a phase.

1. **Lemma 14.5 on encoded inputs, coherent faults** (`QIn.runI_eq_zero`): a good fault run from
   the encoded input `v` vanishes on the registers whose decoded record `r` has
   `K_m v = 0` for every branch `m ↦ r`. The fault run is a superposition of Pauli-fault branches
   from the encoded input (`QIn.mem_span_gensI_prod`), and each such branch is handled by the
   iterated Born-rule level reduction on encoded inputs (`QIn.bornLawI_recT`, from
   `MTower.bornLawI_sft`).
2. **The total Gram form is `κ` times the inner product** (`QIn.gT_eq`): every single-qubit
   Pauli operator `X_q`, `Z_q` is the start of a path of `C`, so by the logical covariance
   (`QIn.gramI_pmat`) the total Gram matrix `T = ∑_r B_r` commutes with all of them, hence is
   scalar (`QIn.eq_smul_one_of_pauli`).
3. **Dead characters** (`W_a = 0`): the Heisenberg evolution dies at a preparation or a
   measurement; the operator inserted there is a spacetime stabilizer from the trivial frame
   flipping `χ_a` (`QIn.exists_spath_flip`), and its lift makes `B_r` invariant under a shift that
   `χ_a` detects, so `B̂_a = 0`.
4. **Live characters** (`W_a` a Hermitian Pauli operator): on the eigenvectors of `W_a` the
   ideal parity `χ_a` is deterministic, so by step 1 `W_a B_r = χ_a(r) B_r` for every `r`, and
   `B̂_a = W_a T = κ W_a`.
5. Fourier inversion over the records: `B_r = κ E_r` (`QIn.gram_runsI`).

## Main statements

* `QIn.runI_eq_zero` (**Lemma 14.5 for good coherent fault runs on encoded inputs**).
* `QIn.sum_chiR_gE`, `QIn.kraus_eq_zero_of_eigen` (the ideal side: the Fourier transform of the
  ideal Gram matrices is the Heisenberg evolution `W_a`; on an eigenvector of `W_a` the ideal
  parity `χ_a` is deterministic).
* `QIn.gT_eq`, `QIn.sum_chiR_gB_dead`, `QIn.mul_gB_live` (steps 2-4 for the noisy side).
* `QIn.gram_runsI` (**Lemma 15.7 in operator form, any input**): for any two good fault paths of
  the level-`L` input tower, `gramQ (recI C L) (runI C L M ψ) (runI C L M' φ) r =
  κ ∑_{m ↦ r} ⟨K_m ψ, K_m φ⟩` with `κ` independent of `ψ`, `φ`, `r`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7, the \*-decoder, eq. (15.67)), Lemma 14.5, Theorem 14.6, Sections 6.1
and 6.2 (the stabilizer formalism), Section 13.2 (magic states).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QIn

open CSSTower HTower STower QCoh CoherentTower MTower QRead

/-! ### Pauli-fault branches from an arbitrary input -/

section Branches

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (β had ph dg : L → Bool) (φ₀ : (Q → F2) → ℂ)

/-- The image `K_{F, m} φ₀` of the input under the Kraus operator of a branch. -/
noncomputable def kvec (F : L → Fault) (P : List (L × Op Q)) (m : L → Bool) : (Q → F2) → ℂ :=
  skprod β had ph dg F P m *ᵥ φ₀

omit [Fintype L] in
theorem kvec_snoc (F : L → Fault) {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (m : L → Bool) (f : Fault) (b : Bool) :
    kvec β had ph dg φ₀ (Function.update F x.1 f) (P ++ [x]) (Function.update m x.1 b) =
      skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 f b *ᵥ kvec β had ph dg φ₀ F P m := by
  simp only [kvec, skprod_snoc, Function.update_self, skprod_update _ _ _ _ _ hx,
    skprod_updateF _ _ _ _ _ hx, mulVec_mulVec]

/-- **The vectors of the Pauli-fault circuits from the input `φ₀`** after the prefix `P`. -/
def gensI (Φ : Finset L) (P : List (L × Op Q)) : Set (StateSp (Cfg L Q) H) :=
  {Ψ | ∃ (s : L → Bool) (F : L → Fault) (m : L → Bool) (h : H),
    (∀ l, l ∉ Φ → F l = 0) ∧ (∀ l, l ∉ P.map Prod.fst → s l = false) ∧
      qrec β F P m = regRec P s ∧ Ψ = vec s (kvec β had ph dg φ₀ F P m) h}

variable {β had ph dg φ₀}

theorem ideal_stepI {Φ : Finset L} {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∉ Φ) (A : Bool → H →L[ℂ] H) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : Ψ ∈ gensI β had ph dg φ₀ Φ P) :
    slotOp x.1 (fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) A Ψ ∈
      Submodule.span ℂ (gensI β had ph dg φ₀ Φ (P ++ [x])) := by
  obtain ⟨s, F, m, h, hF, hs, hrec, rfl⟩ := hΨ
  rw [slotOp_vec _ _ _ (hs x.1 hx)]
  refine Submodule.sum_mem _ fun b _ => Submodule.subset_span ?_
  have hF0 : F x.1 = 0 := hF x.1 hxΦ
  refine ⟨Function.update s x.1 b, F, Function.update m x.1 b, A b h, hF, fun l hl => ?_, ?_, ?_⟩
  · have hne : l ≠ x.1 := fun h => hl (by simp [h])
    rw [Function.update_of_ne hne]
    exact hs l fun h => hl (by simp [h])
  · rw [qrec_snoc, regRec_snoc, Function.update_self, Function.update_self, hF0, flipOf_zero,
      QCoh.bool_add_false, qrec_update _ _ hx, regRec_update hx, hrec]
  · congr 1
    have h := kvec_snoc β had ph dg φ₀ F x hx m 0 b
    rw [← hF0, Function.update_eq_self] at h
    rw [h, hF0]

theorem fault_stepI {Φ : Finset L} {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∈ Φ) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hM : ∀ b, IsLocalMat (opSupp x.2) (M b)) (E : Bool → H →L[ℂ] H)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : Ψ ∈ gensI β had ph dg φ₀ Φ P) :
    slotOp x.1 M E Ψ ∈ Submodule.span ℂ (gensI β had ph dg φ₀ Φ (P ++ [x])) := by
  obtain ⟨s, F, m, h, hF, hs, hrec, rfl⟩ := hΨ
  rw [slotOp_vec _ _ _ (hs x.1 hx)]
  refine Submodule.sum_mem _ fun b _ => ?_
  have hspan := mem_span_skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 b (hM b)
  have h1 := Submodule.apply_mem_span_image_of_mem_span
    ((vecL (Function.update s x.1 b) (E b h)).comp (mulVecR (kvec β had ph dg φ₀ F P m))) hspan
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨N, ⟨f, b', hfb, rfl⟩, rfl⟩
  refine ⟨Function.update s x.1 b, Function.update F x.1 f, Function.update m x.1 b', E b h,
    fun l hl => ?_, fun l hl => ?_, ?_, ?_⟩
  · have hne : l ≠ x.1 := fun h => hl (h ▸ hxΦ)
    rw [Function.update_of_ne hne]
    exact hF l hl
  · have hne : l ≠ x.1 := fun h => hl (by simp [h])
    rw [Function.update_of_ne hne]
    exact hs l fun h => hl (by simp [h])
  · rw [qrec_snoc, regRec_snoc, Function.update_self, Function.update_self, Function.update_self,
      qrec_update _ _ hx, qrec_updateF _ _ hx, regRec_update hx, hrec]
    exact qupd_congr x.1 x.2 hfb _
  · change vec _ (_ *ᵥ _) _ = _
    rw [kvec_snoc β had ph dg φ₀ F x hx m f b']

/-- **The fault-path operators from an arbitrary input are combinations of Pauli-fault
circuits** (Lemma 15.6 with Theorem 10.1, from the input `φ₀`). -/
theorem mem_span_gensI_prod (Φ : Finset L) (h₀ : H) :
    ∀ (P : List (L × Op Q)), (P.map Prod.fst).Nodup →
      ∀ y : L → CoherentTower.Op (Cfg L Q) H,
      (∀ x ∈ P, (x.1 ∉ Φ → ∃ A : Bool → H →L[ℂ] H,
          y x.1 = slotOp x.1 (fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) A) ∧
        (x.1 ∈ Φ → ∃ (n : ℕ) (M : Fin n → Bool → Matrix (Q → F2) (Q → F2) ℂ)
          (E : Fin n → Bool → H →L[ℂ] H),
          (∀ i b, IsLocalMat (opSupp x.2) (M i b)) ∧ y x.1 = ∑ i, slotOp x.1 (M i) (E i))) →
      (P.map fun x => y x.1).reverse.prod (vec 0 φ₀ h₀) ∈
        Submodule.span ℂ (gensI β had ph dg φ₀ Φ P) := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ y _
    refine Submodule.subset_span ⟨0, 0, 0, h₀, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩
    rw [List.map_nil, List.reverse_nil, List.prod_nil, one_apply_eq_self]
    congr 1
    change φ₀ = (1 : Matrix (Q → F2) (Q → F2) ℂ) *ᵥ φ₀
    rw [one_mulVec]
  | append_singleton P x ih =>
    intro hnd y hy
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    have ih' := ih hnd' y fun z hz => hy z (List.mem_append_left _ hz)
    rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
      List.singleton_append, List.prod_cons]
    change y x.1 ((P.map fun x => y x.1).reverse.prod _) ∈ _
    obtain ⟨hid, hfa⟩ := hy x (List.mem_append_right _ (List.mem_singleton_self _))
    by_cases hxΦ : x.1 ∈ Φ
    · obtain ⟨n, M, E, hM, hyx⟩ := hfa hxΦ
      rw [hyx]
      refine map_mem_span (∑ i, slotOp x.1 (M i) (E i) : CoherentTower.Op (Cfg L Q) H).toLinearMap
        (fun v hv => ?_) ih'
      change (∑ i, slotOp x.1 (M i) (E i)) v ∈ _
      rw [FunLike.coe_sum, Finset.sum_apply]
      exact Submodule.sum_mem _ fun i _ => fault_stepI x hx hxΦ (M i) (hM i) (E i) hv
    · obtain ⟨A, hyx⟩ := hid hxΦ
      rw [hyx]
      exact map_mem_span _ (fun v hv => ideal_stepI x hx hxΦ A hv) ih'

/-- **The support of a combination of Pauli-fault vectors from `φ₀`.** -/
theorem exists_branch_of_mem_spanI {Φ : Finset L} {P : List (L × Op Q)}
    {Ψ : StateSp (Cfg L Q) H} (hΨ : Ψ ∈ Submodule.span ℂ (gensI β had ph dg φ₀ Φ P))
    (p : Cfg L Q) (hp : Ψ p ≠ 0) :
    ∃ (F : L → Fault) (m : L → Bool), (∀ l, l ∉ Φ → F l = 0) ∧ qrec β F P m = regRec P p.1 ∧
      kvec β had ph dg φ₀ F P m p.2 ≠ 0 := by
  induction hΨ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s, F, m, h, hF, -, hrec, rfl⟩ := hv
    rw [vec_apply] at hp
    split_ifs at hp with hps
    · refine ⟨F, m, hF, by rw [hps, hrec], fun h0 => hp ?_⟩
      rw [h0, zero_smul]
    · exact absurd rfl hp
  | zero => exact absurd rfl hp
  | add v w _ _ hv hw =>
    rw [PiLp.add_apply] at hp
    by_cases h : v p = 0
    · rw [h, zero_add] at hp
      exact hw hp
    · exact hv h
  | smul c v _ hv =>
    rw [PiLp.smul_apply] at hp
    exact hv (right_ne_zero_of_smul hp)

/-- The product of locations with idle bath maps `ξ₀ ⊗ h` to the fault run tensored with `h`. -/
theorem prod_slotOp_tensVF (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (h : H)
    (ξ₀ : Cfg L Q → ℂ) :
    ∀ P : List (L × Op Q),
      (P.map fun x => (slotOp x.1 (M x.1) (fun _ => ContinuousLinearMap.id ℂ H) :
        CoherentTower.Op (Cfg L Q) H)).reverse.prod (tensV ξ₀ h) = tensV (runF ξ₀ P M) h := by
  intro P
  induction P using List.reverseRecOn with
  | nil => simp [runF]
  | append_singleton P x ih =>
    rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
      List.singleton_append, List.prod_cons, mul_apply_eq_comp, ih,
      slotOp_tensV_const, ContinuousLinearMap.id_apply, runF_snoc]

end Branches

section Support

variable {Out : Type}

/-- **A fault run from an arbitrary input is a superposition of Pauli-fault branches**: a nonzero
amplitude comes from a branch with Pauli faults on the fault path whose record is read from the
register and whose Kraus operator does not annihilate the input. -/
theorem exists_branch_of_runF_ne_zero (D : STower.Circuit Out) {Φ : Finset D.L}
    {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    (φ₀ : (D.Q → F2) → ℂ) {p : Cfg D.L D.Q} (hp : runF (cfgOf φ₀) D.prog M p ≠ 0) :
    ∃ (F : D.L → Fault) (m : D.L → Bool), (∀ l ∉ Φ, F l = 0) ∧
      D.qrecord F m = regRec D.prog p.1 ∧ (D.krausOf F m *ᵥ φ₀) p.2 ≠ 0 := by
  have hmem := mem_span_gensI_prod (H := ℂ) (β := D.basis) (had := D.had) (ph := D.ph)
    (dg := D.dg) (φ₀ := φ₀) Φ (1 : ℂ) D.prog D.nodup
    (fun l => slotOp l (M l) (fun _ => ContinuousLinearMap.id ℂ ℂ)) fun x hx =>
      ⟨fun h => ⟨fun _ => ContinuousLinearMap.id ℂ ℂ, by
        rw [(hM x hx).1 h]
        rfl⟩,
       fun h => ⟨1, fun _ => M x.1, fun _ _ => ContinuousLinearMap.id ℂ ℂ,
        fun _ b => (hM x hx).2 h b, by rw [Fin.sum_univ_one]⟩⟩
  rw [vec_eq_tensV, prod_slotOp_tensVF M 1 (cfgOf φ₀) D.prog] at hmem
  have hp' : tensV (runF (cfgOf φ₀) D.prog M) (1 : ℂ) p ≠ 0 := by
    rw [tensV_apply, smul_eq_mul, mul_one]
    exact hp
  obtain ⟨F, m, hF, hrec, hu⟩ := exists_branch_of_mem_spanI hmem p hp'
  exact ⟨F, m, hF, hrec, hu⟩

theorem re_dotProduct_star' {n : Type} [Fintype n] (v : n → ℂ) :
    (v ⬝ᵥ star v).re = ∑ s, ‖v s‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The Born probability of a branch on a pure input is `‖K v‖²`. -/
theorem re_trace_pure' {n : Type} [Fintype n] (K : Matrix n n ℂ) (v : n → ℂ) :
    (trace (K * vecMulVec v (star v) * Kᴴ)).re = ∑ s, ‖(K *ᵥ v) s‖ ^ 2 := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.trace_vecMulVec,
    re_dotProduct_star']

/-- A pure state of norm one is a density matrix. -/
theorem isDensity_pure {n : Type} [Fintype n] {v : n → ℂ} (hv : ∑ s, ‖v s‖ ^ 2 = 1) :
    IsDensity (vecMulVec v (star v)) where
  psd := posSemidef_vecMulVec_self_star v
  trace_eq := by
    rw [Matrix.trace_vecMulVec]
    apply Complex.ext
    · rw [re_dotProduct_star', hv, Complex.one_re]
    · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.one_im]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]

/-- **The encoded pure input**: the input of the level `k` of a pure state is the pure state of
its encoding. -/
theorem inputI_pure (C : STower.Circuit Out) (v : (C.Q → F2) → ℂ) :
    ∀ k, inputI C (vecMulVec v (star v)) k = vecMulVec (encVI C k v) (star (encVI C k v))
  | 0 => rfl
  | k + 1 => by
    change encode (towerI C k).prog (inputI C (vecMulVec v (star v)) k) = _
    rw [inputI_pure C v k, encode, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec]
    rfl

/-- The record distribution on a pure input at a record is the sum of `‖K_m v‖²` over the
branches of that record. -/
theorem recDistI_pure (D : STower.Circuit Out) (v : (D.Q → F2) → ℂ) (F : D.L → Fault)
    (r : D.L → Bool) :
    recDistI D (vecMulVec v (star v)) F r =
      ∑ m, if D.qrecord F m = r then ∑ s, ‖(D.krausOf F m *ᵥ v) s‖ ^ 2 else 0 := by
  unfold recDistI
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [re_trace_pure']

end Support

/-! ### Linearity in the input -/

section Linear

variable {Out : Type}

/-- The encoder of the level `k` as a matrix. -/
noncomputable def encMI (C : STower.Circuit Out) :
    (k : ℕ) → Matrix ((towerI C k).Q → F2) (C.Q → F2) ℂ
  | 0 => (1 : Matrix (C.Q → F2) (C.Q → F2) ℂ)
  | k + 1 => encM (towerI C k).prog * encMI C k

theorem encVI_eq (C : STower.Circuit Out) :
    ∀ (k : ℕ) (φ : (C.Q → F2) → ℂ), encVI C k φ = encMI C k *ᵥ φ
  | 0, φ => by
    change φ = (1 : Matrix (C.Q → F2) (C.Q → F2) ℂ) *ᵥ φ
    rw [one_mulVec]
  | k + 1, φ => by
    change encM _ *ᵥ encVI C k φ = (encM _ * encMI C k) *ᵥ φ
    rw [encVI_eq C k φ, mulVec_mulVec]

/-- **A fault run is linear in the input.** -/
theorem runI_comb (C : STower.Circuit Out) (L : ℕ)
    (M : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → (C.Q → F2) → ℂ) :
    runI C L M (fun x => ∑ i ∈ s, c i * f i x) = fun p => ∑ i ∈ s, c i * runI C L M (f i) p := by
  have h : encVI C L (fun x => ∑ i ∈ s, c i * f i x) =
      fun y => ∑ i ∈ s, c i * encVI C L (f i) y := by
    funext y
    simp only [encVI_eq, mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  unfold runI
  rw [h, cfgOf_comb, runF_comb]

theorem runI_smul (C : STower.Circuit Out) (L : ℕ)
    (M : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ)
    (c : ℂ) (f : (C.Q → F2) → ℂ) : runI C L M (c • f) = c • runI C L M f := by
  have h := runI_comb C L M (univ : Finset Unit) (fun _ => c) (fun _ => f)
  simp only [univ_unique, sum_singleton] at h
  exact h

/-- The computational basis vector `|y⟩`. -/
def bv {X : Type} [DecidableEq X] (y : X) : X → ℂ := fun x => if x = y then 1 else 0

theorem eq_sum_bv {X : Type} [Fintype X] [DecidableEq X] (ψ : X → ℂ) :
    ψ = fun x => ∑ y, ψ y * bv y x := by
  funext x
  simp [bv]

theorem gramQ_comb2 {X : Type} [Fintype X] {O : Type} [DecidableEq O] (f : X → O)
    {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → ℂ) (d : κ → ℂ) (ξ : ι → X → ℂ)
    (ξ' : κ → X → ℂ) (o : O) :
    gramQ f (fun p => ∑ i, c i * ξ i p) (fun p => ∑ k, d k * ξ' k p) o =
      ∑ i, ∑ k, star (c i) * d k * gramQ f (ξ i) (ξ' k) o := by
  unfold gramQ
  simp_rw [star_sum, star_mul', sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem gramQ_smul {X : Type} [Fintype X] {O : Type} [DecidableEq O] (f : X → O) (c d : ℂ)
    (ξ ξ' : X → ℂ) (o : O) :
    gramQ f (c • ξ) (d • ξ') o = star c * d * gramQ f ξ ξ' o := by
  unfold gramQ
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

/-- **The decoded Gram matrix** of two fault runs at the record `r`, on the computational basis
of the input. -/
noncomputable def gB (C : STower.Circuit Out) (L : ℕ)
    (M M' : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ)
    (r : C.L → Bool) : Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  fun y y' => gramQ (recI C L) (runI C L M (bv y)) (runI C L M' (bv y')) r

/-- **The decoded Gram form is sesquilinear in the inputs**, with the matrix `gB`. -/
theorem gram_eq_gB (C : STower.Circuit Out) (L : ℕ)
    (M M' : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ)
    (ψ φ : (C.Q → F2) → ℂ) (r : C.L → Bool) :
    gramQ (recI C L) (runI C L M ψ) (runI C L M' φ) r = star ψ ⬝ᵥ (gB C L M M' r *ᵥ φ) := by
  have e1 : runI C L M ψ = fun p => ∑ y, ψ y * runI C L M (bv y) p := by
    conv_lhs => rw [eq_sum_bv ψ]
    exact runI_comb C L M univ ψ bv
  have e2 : runI C L M' φ = fun p => ∑ y, φ y * runI C L M' (bv y) p := by
    conv_lhs => rw [eq_sum_bv φ]
    exact runI_comb C L M' univ φ bv
  rw [e1, e2, gramQ_comb2]
  simp only [dotProduct, mulVec, Pi.star_apply, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [gB]
  ring

end Linear

/-! ### Lemma 14.5 for good coherent fault runs on encoded inputs -/

section SupportRuns

variable {Out : Type}

theorem runI_eq_zero_of_norm (C : STower.Circuit Out) (L : ℕ) {Φ : Finset (towerI C L).L}
    (hΦ : cbadI C L Φ = ∅)
    {M : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ}
    (hM : M ∈ Frames (towerI C L) Φ) {v : (C.Q → F2) → ℂ} (hv1 : ∑ y, ‖v y‖ ^ 2 = 1)
    (r : C.L → Bool) (hv : ∀ m, C.qrecord 0 m = r → C.krausOf 0 m *ᵥ v = 0)
    (p : Cfg (towerI C L).L (towerI C L).Q) (hp : recI C L p = r) : runI C L M v p = 0 := by
  by_contra hne
  obtain ⟨F, m, hF, hrec, hu⟩ := exists_branch_of_runF_ne_zero (towerI C L) hM (encVI C L v) hne
  set ρ := vecMulVec v (star v)
  have hρ : IsDensity ρ := isDensity_pure hv1
  have hρL : IsDensity (inputI C ρ L) := isDensity_inputI C hρ L
  have hpos : 0 < recDistI (towerI C L) (inputI C ρ L) F (regRec (towerI C L).prog p.1) := by
    rw [inputI_pure, recDistI_pure]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun m' =>
      if (towerI C L).qrecord F m' = regRec (towerI C L).prog p.1 then
        ∑ s, ‖((towerI C L).krausOf F m' *ᵥ encVI C L v) s‖ ^ 2 else 0) (fun m' _ => ?_)
        (mem_univ m))
    · simp only [hrec, ↓reduceIte]
      refine lt_of_lt_of_le (by positivity) (single_le_sum (f := fun s =>
        ‖((towerI C L).krausOf F m *ᵥ encVI C L v) s‖ ^ 2) (fun _ _ => by positivity)
        (mem_univ p.2))
    · split_ifs
      · exact sum_nonneg fun _ _ => by positivity
      · exact le_rfl
  have hB : recDistI (towerI C L) (inputI C ρ L) F (regRec (towerI C L).prog p.1) ≤
      bornLawI (recT C L) (inputI C ρ L) F (recI C L p) := by
    change _ ≤ ∑ r', if decI C L r' = recI C L p then
      recDistI (towerI C L) (inputI C ρ L) F r' else 0
    refine le_trans (le_of_eq (ite_eq_left rfl).symm) (single_le_sum (f := fun r' =>
      if decI C L r' = recI C L p then recDistI (towerI C L) (inputI C ρ L) F r' else 0)
      (fun r' _ => ?_) (mem_univ (regRec (towerI C L).prog p.1)))
    split_ifs
    · exact recDistI_nonneg (towerI C L) hρL.psd F r'
    · exact le_rfl
  rw [bornLawI_recT C hρ L Φ F hF hΦ, bornLawI_recT_zero, hp, recDistI_pure] at hB
  have h0 : (∑ m', if C.qrecord 0 m' = r then
      ∑ s, ‖(C.krausOf 0 m' *ᵥ v) s‖ ^ 2 else 0) = 0 :=
    sum_eq_zero fun m' _ => by
      split_ifs with h
      · simp [hv m' h]
      · rfl
  linarith

/-- **Lemma 14.5 for good coherent fault runs on encoded inputs**: a good fault run from the
encoded input `v` has no amplitude on the registers whose decoded record `r` is impossible for
`v` (every branch `m ↦ r` of the ideal circuit annihilates `v`). -/
theorem runI_eq_zero (C : STower.Circuit Out) (L : ℕ) {Φ : Finset (towerI C L).L}
    (hΦ : cbadI C L Φ = ∅)
    {M : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ}
    (hM : M ∈ Frames (towerI C L) Φ) (v : (C.Q → F2) → ℂ) (r : C.L → Bool)
    (hv : ∀ m, C.qrecord 0 m = r → C.krausOf 0 m *ᵥ v = 0)
    (p : Cfg (towerI C L).L (towerI C L).Q) (hp : recI C L p = r) : runI C L M v p = 0 := by
  set S := ∑ y, ‖v y‖ ^ 2
  by_cases h0 : S = 0
  · have hv0 : v = 0 := funext fun y => by
      have := (sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).mp h0 y (mem_univ y)
      simpa using this
    have e : v = (0 : ℂ) • v := by rw [hv0, smul_zero]
    rw [e, runI_smul, zero_smul]
    rfl
  · have hS : 0 < S := lt_of_le_of_ne (sum_nonneg fun _ _ => by positivity) (Ne.symm h0)
    set c : ℝ := (Real.sqrt S)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hS)
    have hv1 : ∑ y, ‖((c : ℂ) • v) y‖ ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      change c ^ 2 * S = 1
      rw [inv_pow, Real.sq_sqrt hS.le, inv_mul_cancel₀ h0]
    have h := runI_eq_zero_of_norm C L hΦ hM hv1 r (fun m hm => by
      rw [Matrix.mulVec_smul, hv m hm, smul_zero]) p hp
    rw [runI_smul, Pi.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hc)

end SupportRuns

/-! ### Basis vectors and Pauli matrices -/

section Basis

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem pmat_x_bv (a y : Q → F2) : pmat a 0 *ᵥ bv y = bv (y + a) := by
  funext σ
  rw [pmat_mulVec_apply', zero_dotProduct, sg_zero, one_mul]
  simp only [bv]
  by_cases h : σ = y + a
  · rw [ite_eq_left h, ite_eq_left (by rw [h, add_assoc, F2.vec_add_self, add_zero])]
  · rw [ite_eq_right h, ite_eq_right fun e => h (by rw [← e, add_assoc, F2.vec_add_self,
      add_zero])]

theorem pmat_z_bv (b y : Q → F2) : pmat 0 b *ᵥ bv y = sg (b ⬝ᵥ y) • bv y := by
  funext σ
  rw [pmat_mulVec_apply', add_zero, Pi.smul_apply, smul_eq_mul]
  simp only [bv]
  by_cases h : σ = y
  · subst h
    simp
  · simp [h]

theorem star_bv_dot_mulVec_bv (A : Matrix (Q → F2) (Q → F2) ℂ) (y y' : Q → F2) :
    star (bv y) ⬝ᵥ (A *ᵥ bv y') = A y y' := by
  simp [bv, dotProduct, mulVec]

theorem star_mulVec_dot (A : Matrix (Q → F2) (Q → F2) ℂ) (x u : (Q → F2) → ℂ) :
    star (A *ᵥ x) ⬝ᵥ u = star x ⬝ᵥ (Aᴴ *ᵥ u) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- **A matrix commuting with every single-qubit Pauli operator is scalar** (stated as the
invariance of its entries under the translations `X_q` and the signs `Z_q`). -/
theorem eq_smul_one_of_pauli (T : Matrix (Q → F2) (Q → F2) ℂ)
    (hx : ∀ q y y', T (y + Pi.single q 1) (y' + Pi.single q 1) = T y y')
    (hz : ∀ q y y', sg (y q) * sg (y' q) * T y y' = T y y') : T = T 0 0 • 1 := by
  have hoff : ∀ y y', y ≠ y' → T y y' = 0 := by
    intro y y' hne
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
    have h := hz q y y'
    have hs : sg (y q) * sg (y' q) = -1 := by
      rcases F2.eq_zero_or_eq_one (y q) with h1 | h1 <;>
        rcases F2.eq_zero_or_eq_one (y' q) with h2 | h2 <;> simp_all
    rw [hs] at h
    have : (2 : ℂ) * T y y' = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hdiag : ∀ (S : Finset Q) (y : Q → F2), (∀ q ∉ S, y q = 0) → T y y = T 0 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y hy
      have : y = 0 := funext fun q => hy q (notMem_empty q)
      rw [this]
    | insert j S hj ih =>
      intro y hy
      by_cases hyj : y j = 0
      · exact ih y fun q hq => by
          by_cases hqj : q = j
          · rw [hqj]; exact hyj
          · exact hy q (by simp [hqj, hq])
      · have e := hx j (y + Pi.single j 1) (y + Pi.single j 1)
        rw [add_assoc, F2.vec_add_self, add_zero] at e
        rw [e]
        refine ih _ fun q hq => ?_
        by_cases hqj : q = j
        · subst hqj
          rcases F2.eq_zero_or_eq_one (y q) with h1 | h1
          · exact absurd h1 hyj
          · simp [h1]
            rfl
        · rw [Pi.add_apply, Pi.single_eq_of_ne hqj, add_zero]
          exact hy q (by simp [hqj, hq])
  ext y y'
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : y = y'
  · subst h
    rw [ite_eq_left rfl, mul_one]
    exact hdiag univ y fun q hq => absurd (mem_univ q) hq
  · rw [ite_eq_right h, mul_zero]
    exact hoff y y' h

end Basis

/-! ### Fourier inversion over the records -/

section Fourier

variable {L : Type} [Fintype L] [DecidableEq L] {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem sum_chiR_smul (Z : (L → Bool) → E) (r₀ : L → Bool) :
    ∑ a, (chiR a r₀ : ℂ) • ∑ r, (chiR a r : ℂ) • Z r = (2 : ℂ) ^ Fintype.card L • Z r₀ := by
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  have e : ∀ r, ∑ a, ((chiR a r₀ : ℂ) * chiR a r) • Z r =
      (if r = r₀ then (2 : ℂ) ^ Fintype.card L else 0) • Z r := by
    intro r
    rw [← sum_smul]
    congr 1
    have h := sum_chiR (r₀ + r)
    simp only [chiR_add] at h
    rw [← Complex.ofReal_inj] at h
    push_cast at h
    rw [h]
    by_cases hr : r = r₀
    · subst hr
      simp [bvec_add_self]
    · have : ¬ r₀ + r = 0 := fun h' => hr (bvec_eq_of_add_eq_zero h').symm
      simp [this, hr]
  simp only [e, ite_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte]

/-- **Fourier inversion** for functions of the records with values in a complex vector space. -/
theorem eq_of_chiR_smul {X Y : (L → Bool) → E}
    (h : ∀ a, ∑ r, (chiR a r : ℂ) • X r = ∑ r, (chiR a r : ℂ) • Y r) : X = Y := by
  funext r₀
  have h1 := sum_chiR_smul X r₀
  have h2 := sum_chiR_smul Y r₀
  simp only [h] at h1
  rw [h1] at h2
  exact smul_right_injective E (pow_ne_zero _ (two_ne_zero : (2 : ℂ) ≠ 0)) h2

theorem sum_chiR_shift (Z : (L → Bool) → E) (a t : L → Bool) :
    ∑ r, (chiR a r : ℂ) • Z (r + t) = (chiR a t : ℂ) • ∑ r, (chiR a r : ℂ) • Z r := by
  rw [smul_sum]
  refine (Fintype.sum_equiv (Equiv.addRight t) _ _ fun r => ?_)
  simp only [Equiv.coe_addRight, chiR_add, smul_smul]
  congr 1
  have := chiR_pm a t
  rcases this with h | h <;> simp [h]

end Fourier

/-! ### The ideal Gram matrix and the Heisenberg picture -/

section Ideal

variable {Out : Type}

/-- **The ideal Gram matrix of the record `r`**: `E_r = ∑_{m ↦ r} K_mᴴ K_m`. -/
noncomputable def gE (C : STower.Circuit Out) (r : C.L → Bool) : Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  ∑ m, if C.qrecord 0 m = r then (C.krausOf 0 m)ᴴ * C.krausOf 0 m else 0

/-- **The Fourier transform of the ideal Gram matrices is the Heisenberg evolution**. -/
theorem sum_chiR_gE (C : STower.Circuit Out) (a : C.L → Bool) :
    ∑ r, (chiR a r : ℂ) • gE C r = pmatO (C.heis 0 a) := by
  have h := heis_progS C.basis C.had C.ph C.dg a 0 C.prog C.nodup (some (0, 0, 0))
  rw [C.toCircuit.length_prog] at h
  have h' := smul_right_injective _ (pow_ne_zero (Fintype.card C.L) (two_ne_zero : (2 : ℂ) ≠ 0)) h
  have hm : pmatO (some ((0, 0, 0) : PV C.Q)) = 1 := ATower.pmat4_zero
  simp only [hm, Matrix.mul_one] at h'
  rw [STower.Circuit.heis, ← h']
  unfold gE
  simp only [smul_sum, smul_ite, smul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  rfl

theorem gE_conjTranspose (C : STower.Circuit Out) (r : C.L → Bool) : (gE C r)ᴴ = gE C r := by
  unfold gE
  rw [conjTranspose_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [conjTranspose_mul, conjTranspose_conjTranspose]
  · exact conjTranspose_zero

theorem heis_conjTranspose (C : STower.Circuit Out) (a : C.L → Bool) :
    (pmatO (C.heis 0 a))ᴴ = pmatO (C.heis 0 a) := by
  rw [← sum_chiR_gE, conjTranspose_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [conjTranspose_smul, gE_conjTranspose]
  congr 1
  exact Complex.conj_ofReal _

theorem pmat4_mul_self_of_herm {Q : Type} [Fintype Q] [DecidableEq Q] {w : PV Q}
    (h : (pmat4 w)ᴴ = pmat4 w) : pmat4 w * pmat4 w = 1 := by
  have e : pmat4 w = Pauli.toMatrix (⟨toF w.2.1, toF w.2.2, w.1⟩ : Pauli Q) := by
    rw [toMatrix_eq_pmat, pmat4, Pauli.phaseChar_apply]
  conv_lhs => arg 2; rw [← h]
  rw [e]
  exact toMatrix_mul_conjTranspose _

/-- `⟨v, E_r v⟩ = ∑_{m ↦ r} ‖K_m v‖²`. -/
theorem dot_gE (C : STower.Circuit Out) (v : (C.Q → F2) → ℂ) (r : C.L → Bool) :
    star v ⬝ᵥ (gE C r *ᵥ v) = ((recDistI C (vecMulVec v (star v)) 0 r : ℝ) : ℂ) := by
  rw [recDistI_pure]
  unfold gE
  rw [Matrix.sum_mulVec univ, dotProduct_sum]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [← mulVec_mulVec, ← star_mulVec_dot]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    exact sum_congr rfl fun s _ => by rw [Complex.star_def, Complex.conj_mul']
  · simp

/-- **On an eigenvector of the Heisenberg evolution of `χ_a`, the parity `χ_a` of the ideal
record is deterministic**: the branches of the records with the other parity annihilate it. -/
theorem kraus_eq_zero_of_eigen (C : STower.Circuit Out) (a : C.L → Bool) {μ : ℝ}
    (hμ : μ = 1 ∨ μ = -1) {v : (C.Q → F2) → ℂ}
    (hv : pmatO (C.heis 0 a) *ᵥ v = (μ : ℂ) • v) {r : C.L → Bool} (hr : chiR a r = -μ) :
    ∀ m, C.qrecord 0 m = r → C.krausOf 0 m *ᵥ v = 0 := by
  set ρ := vecMulVec v (star v)
  set R := recDistI C ρ 0
  have hR : ∀ r', 0 ≤ R r' := fun r' => recDistI_nonneg C (posSemidef_vecMulVec_self_star v) 0 r'
  set S := ∑ s, ‖v s‖ ^ 2
  have hsum : ∑ r', R r' = S := by
    rw [sum_recDistI, Matrix.trace_vecMulVec, re_dotProduct_star']
  have hf : ∑ r', R r' * chiR a r' = μ * S := by
    have h := fourier_recDistI C ρ 0 a
    rw [fhat] at h
    rw [h, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
      ← Matrix.dotProduct_mulVec, hv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      dotProduct_comm, re_dotProduct_star']
  have hz : ∑ r', R r' * (1 - μ * chiR a r') = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
    have : ∑ r', R r' * (μ * chiR a r') = μ * (μ * S) := by
      rw [← hf, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [this, hsum]
    rcases hμ with rfl | rfl <;> ring
  have hnn : ∀ r' ∈ univ, 0 ≤ R r' * (1 - μ * chiR a r') := fun r' _ => by
    refine mul_nonneg (hR r') ?_
    rcases hμ with rfl | rfl <;> rcases chiR_pm a r' with h | h <;> rw [h] <;> norm_num
  have h0 := (sum_eq_zero_iff_of_nonneg hnn).mp hz r (mem_univ r)
  have h2 : 1 - μ * chiR a r = 2 := by
    rw [hr]
    rcases hμ with rfl | rfl <;> norm_num
  rw [h2] at h0
  have hRr : R r = 0 := by linarith
  have hRr' : (∑ m', if C.qrecord 0 m' = r then
      ∑ s, ‖(C.krausOf 0 m' *ᵥ v) s‖ ^ 2 else 0) = 0 := by
    rw [← recDistI_pure]
    exact hRr
  intro m hm
  have h1 := (sum_eq_zero_iff_of_nonneg (fun m' _ => by
    split_ifs
    · exact sum_nonneg fun _ _ => by positivity
    · exact le_rfl)).mp hRr' m (mem_univ m)
  rw [ite_eq_left hm] at h1
  funext s
  have := (sum_eq_zero_iff_of_nonneg (fun s _ => by positivity)).mp h1 s (mem_univ s)
  simpa using this

end Ideal

/-! ### Paths of the ideal circuit -/

section Paths

variable {Out : Type}

/-- **Every frame starts a binary symplectic path of the ideal circuit** (the forward push of
the stabilizer formalism through every location). -/
theorem exists_spath (C : STower.Circuit Out) (w : Fr C.Q) :
    ∃ (wf : Fr C.Q) (F : C.L → Bool), SPath C.basis C.had C.ph ∅ C.prog w wf F := by
  set U : PFrame C.L C.Q := ⟨0, fun _ _ => 1, ⟨w.1, w.2, 0⟩⟩
  obtain ⟨V, hV⟩ := exists_chain C C.prog U (fun _ h => h) C.nodup fun _ _ => ⟨rfl, rfl⟩
  exact ⟨_, _, spath_of_achain C C.nodup (achain_empty_of_chain C (fun _ h => h) hV)⟩

/-- **A dead character is flipped by a spacetime stabilizer from the trivial frame**: if the
Heisenberg evolution of `χ_a` dies, the operator conjugate to it, inserted where it dies, starts a
path of the ideal circuit from the trivial frame whose record flip `χ_a` detects (the first case
of `QCoh.exists_stab_of_fhat_eq_zero`, which does not see the input). -/
theorem exists_spath_flip (C : STower.Circuit Out) (a : C.L → Bool) (hW : C.heis 0 a = none) :
    ∃ (wf : Fr C.Q) (F : C.L → Bool), SPath C.basis C.had C.ph ∅ C.prog (0, 0) wf F ∧
      chiR a (regRec C.prog F) = -1 := by
  have hsub : ∀ x ∈ C.prog, x ∈ C.prog := fun _ h => h
  have hheis : C.heis 0 a =
      sback C.basis C.had C.ph C.dg a 0 C.prog (some ((0 : ZMod 4), 0, 0)) := rfl
  rw [hheis] at hW
  obtain ⟨P₁, x, P₂, w, hP, hP₂, hx⟩ :=
    exists_split_none C.basis C.had C.ph C.dg a 0 C.prog _ hW (by simp)
  rw [Pi.zero_apply] at hx
  obtain ⟨q, hop, hbit⟩ := sstep_eq_none hx
  have hnd := C.nodup
  rw [hP, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hxmem : x ∈ C.prog := by rw [hP]; simp
  have hsub₂ : ∀ y ∈ P₂, y ∈ C.prog := fun y hy => by rw [hP]; simp [hy]
  have hnd₂ : (P₂.map Prod.fst).Nodup := (List.nodup_cons.mp hnd.2.1).2
  have hx₂ : x.1 ∉ P₂.map Prod.fst := (List.nodup_cons.mp hnd.2.1).1
  obtain ⟨ν, hν, hK⟩ := insert_step (C.basis x.1) (C.had x.1) (C.ph x.1) (C.dg x.1) hop
  set σ : Pauli C.Q := if C.basis x.1 then Pauli.X q else Pauli.Z q with hσ
  set J : PFrame C.L C.Q := (PFrame.idF : PFrame C.L C.Q).next x.1 false ν σ with hJ
  have hstep : FStep x.1 (idealM C x.1) PFrame.idF J := by
    refine ⟨false, ν, σ, ⟨rfl, rfl⟩, hν, ?_, rfl⟩
    rw [idealM_apply C hxmem]
    exact hK
  have hclean : ∀ y ∈ P₂, J.Clean y.1 := by
    intro y hy
    have hne : y.1 ≠ x.1 := fun h => hx₂ (h ▸ List.mem_map_of_mem hy)
    refine ⟨?_, by simp [hJ, PFrame.next, Function.update_of_ne hne, PFrame.idF]⟩
    simp only [hJ, PFrame.next, Function.update_of_ne hne, PFrame.idF]
    rfl
  obtain ⟨V, hV⟩ := exists_chain C P₂ J hsub₂ hnd₂ hclean
  have hfull : Chain (idealM C) C.prog PFrame.idF V := by
    rw [hP]
    exact chain_append _ (chain_idF _ P₁) ⟨J, hstep, hV⟩
  have hsp := spath_of_achain C C.nodup (achain_empty_of_chain C hsub hfull)
  refine ⟨_, _, hsp, ?_⟩
  have hpair := chain_pairing C a P₂ J V hsub₂ hnd₂ hV _ 1 (conj_end V.pauli)
  rw [hP₂] at hpair
  have hconj : (Pauli.toMatrix J.pauli)ᴴ * pmatO (some w) * Pauli.toMatrix J.pauli =
      -pmatO (some w) := by
    change (Pauli.toMatrix σ)ᴴ * pmat4 w * Pauli.toMatrix σ = -pmat4 w
    rw [hσ]
    cases hb : C.basis x.1
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbit
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [conj_Z_pmat4, hbit, bf_true, sg_one, neg_one_smul]
    · simp only [hb, ↓reduceIte] at hbit
      simp only [↓reduceIte]
      rw [conj_X_pmat4, hbit, bf_true, sg_one, neg_one_smul]
  rw [hconj, one_mul] at hpair
  have h2 := eq_neg_one_of_smul (pmat4_ne_zero w) (chiR_pm a _) hpair
  have hzero : ∀ y ∈ P₁ ++ [x], V.flip y.1 = false := by
    intro y hy
    have hy₂ : y.1 ∉ P₂.map Prod.fst := by
      rcases List.mem_append.mp hy with hy | hy
      · exact fun h => hnd.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_cons_of_mem _ h) rfl
      · rw [List.mem_singleton] at hy
        rw [hy]
        exact hx₂
    rw [chain_flip_of_notMem hV _ hy₂]
    by_cases hyx : y.1 = x.1
    · rw [hyx]
      simp [hJ, PFrame.next]
    · simp only [hJ, PFrame.next, Function.update_of_ne hyx, PFrame.idF]
      rfl
  rw [hP, show P₁ ++ x :: P₂ = (P₁ ++ [x]) ++ P₂ by simp, regRec_append_of_zero _ _ _ hzero]
  exact h2

end Paths

/-! ### Lemma 15.7 in operator form on encoded inputs -/

section Main

variable {Out : Type} (C : STower.Circuit Out) (L : ℕ) {Φ Φ' : Finset (towerI C L).L}
  {M M' : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ}

/-- The total Gram matrix of two fault runs (all records). -/
noncomputable def gT (M M' : (towerI C L).L → Bool →
    Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ) : Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  ∑ r, gB C L M M' r

theorem sum_shift {E : Type*} [AddCommMonoid E] (Z : (C.L → Bool) → E) (t : C.L → Bool) :
    ∑ r, Z (r + t) = ∑ r, Z r :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ => rfl

variable {C L}

/-- **The total Gram matrix of two good fault runs is scalar**: by the logical covariance, it is
invariant under every `X_q` and every `Z_q`. -/
theorem gT_eq (hΦ : cbadI C L Φ = ∅) (hΦ' : cbadI C L Φ' = ∅) (hM : M ∈ Frames (towerI C L) Φ)
    (hM' : M' ∈ Frames (towerI C L) Φ') : gT C L M M' = gT C L M M' 0 0 • 1 := by
  refine eq_smul_one_of_pauli _ (fun q y y' => ?_) (fun q y y' => ?_)
  · obtain ⟨wf, F, hp⟩ := exists_spath C (Pi.single q 1, 0)
    have h := fun r => gramI_pmat C hp L hΦ hΦ' hM hM' (bv y) (bv y') r
    simp only [pmat_x_bv] at h
    simp only [gT, Matrix.sum_apply]
    rw [← sum_shift C (fun r => gB C L M M' r y y') (regRec C.prog F)]
    exact sum_congr rfl fun r _ => h r
  · obtain ⟨wf, F, hp⟩ := exists_spath C (0, Pi.single q 1)
    have h := fun r => gramI_pmat C hp L hΦ hΦ' hM hM' (bv y) (bv y') r
    simp only [pmat_z_bv, runI_smul, gramQ_smul, star_sg, single_dotProduct, one_mul] at h
    simp only [gT, Matrix.sum_apply, mul_sum]
    rw [← sum_shift C (fun r => gB C L M M' r y y') (regRec C.prog F)]
    exact sum_congr rfl fun r _ => h r

/-- **Dead characters**: if the Heisenberg evolution of `χ_a` dies, the Fourier coefficient of
the decoded Gram matrices of two good fault runs at `a` vanishes. -/
theorem sum_chiR_gB_dead (hΦ : cbadI C L Φ = ∅) (hΦ' : cbadI C L Φ' = ∅)
    (hM : M ∈ Frames (towerI C L) Φ) (hM' : M' ∈ Frames (towerI C L) Φ') (a : C.L → Bool)
    (hW : C.heis 0 a = none) : ∑ r, (chiR a r : ℂ) • gB C L M M' r = 0 := by
  obtain ⟨wf, F, hp, hchi⟩ := exists_spath_flip C a hW
  have hsh : ∀ r, gB C L M M' r = gB C L M M' (r + regRec C.prog F) := fun r => by
    ext y y'
    have h := gramI_pmat C hp L hΦ hΦ' hM hM' (bv y) (bv y') r
    simp only [pmat_zero_zero, one_mulVec] at h
    exact h
  set X := ∑ r, (chiR a r : ℂ) • gB C L M M' r
  have e : X = -X := by
    calc X = ∑ r, (chiR a r : ℂ) • gB C L M M' (r + regRec C.prog F) :=
          sum_congr rfl fun r _ => by rw [← hsh]
      _ = -X := by rw [sum_chiR_shift, hchi]; simp [X]
  have : (2 : ℂ) • X = 0 := by rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel X
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- The spectral projector `(1 + μ W) / 2` of an involution `W`. -/
noncomputable def hproj {n : Type} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) (μ : ℂ) :
    Matrix n n ℂ :=
  (1 / 2 : ℂ) • (1 + μ • W)

theorem mul_hproj {n : Type} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} (hWW : W * W = 1)
    {μ : ℂ} (hμ : μ * μ = 1) : W * hproj W μ = μ • hproj W μ := by
  unfold hproj
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hWW, smul_comm μ,
    smul_add μ, smul_smul μ μ, hμ, one_smul, add_comm (W) (μ • (1 : Matrix n n ℂ))]

theorem hproj_herm {n : Type} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} (hWh : Wᴴ = W)
    (μ : ℝ) : (hproj W μ)ᴴ = hproj W μ := by
  unfold hproj
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hWh]
  simp [Complex.conj_ofReal]

theorem hproj_add {n : Type} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    hproj W 1 + hproj W (-1) = 1 := by
  unfold hproj
  rw [← smul_add, one_smul, neg_one_smul, add_add_add_comm, add_neg_cancel, add_zero,
    ← two_smul ℂ (1 : Matrix n n ℂ), smul_smul]
  norm_num

/-- **Live characters**: if the Heisenberg evolution `W` of `χ_a` is a Hermitian Pauli operator,
then `W B_r = χ_a(r) B_r` for the decoded Gram matrix of two good fault runs at every record. -/
theorem mul_gB_live (hΦ : cbadI C L Φ = ∅) (a : C.L → Bool)
    (hM : M ∈ Frames (towerI C L) Φ) (hWh : (pmatO (C.heis 0 a))ᴴ = pmatO (C.heis 0 a))
    (hWW : pmatO (C.heis 0 a) * pmatO (C.heis 0 a) = 1) (r : C.L → Bool) :
    pmatO (C.heis 0 a) * gB C L M M' r = (chiR a r : ℂ) • gB C L M M' r := by
  set W := pmatO (C.heis 0 a)
  set G := gB C L M M' r
  have kill : ∀ μ : ℝ, (μ = 1 ∨ μ = -1) → chiR a r = -μ → hproj W μ * G = 0 := by
    intro μ hμ hr
    ext y y'
    rw [Matrix.zero_apply, ← star_bv_dot_mulVec_bv (hproj W μ * G) y y', ← mulVec_mulVec]
    conv_lhs => rw [← hproj_herm hWh μ]
    rw [← star_mulVec_dot, ← gram_eq_gB]
    have hv : W *ᵥ (hproj W μ *ᵥ bv y) = (μ : ℂ) • (hproj W μ *ᵥ bv y) := by
      rw [mulVec_mulVec, mul_hproj hWW (by rcases hμ with rfl | rfl <;> norm_num), smul_mulVec]
    have h0 := runI_eq_zero C L hΦ hM (hproj W μ *ᵥ bv y) r (kraus_eq_zero_of_eigen C a hμ hv hr)
    unfold gramQ
    exact sum_eq_zero fun p hp => by rw [h0 p (mem_filter.mp hp).2, star_zero, zero_mul]
  have hsplit : W * G = hproj W 1 * G - hproj W (-1) * G := by
    calc W * G = W * ((hproj W 1 + hproj W (-1)) * G) := by rw [hproj_add, Matrix.one_mul]
      _ = (W * hproj W 1) * G + (W * hproj W (-1)) * G := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = hproj W 1 * G - hproj W (-1) * G := by
          rw [mul_hproj hWW (by norm_num), mul_hproj hWW (by norm_num), Matrix.smul_mul,
            Matrix.smul_mul, one_smul, neg_one_smul, sub_eq_add_neg]
  have hB : G = hproj W 1 * G + hproj W (-1) * G := by
    rw [← Matrix.add_mul, hproj_add, Matrix.one_mul]
  rcases chiR_pm a r with h | h
  · have h1 : hproj W (-1) * G = 0 := by
      have := kill (-1) (Or.inr rfl) (by rw [h]; norm_num)
      simpa using this
    rw [hsplit, h1, sub_zero, h, Complex.ofReal_one, one_smul]
    conv_rhs => rw [hB, h1, add_zero]
  · have h1 : hproj W 1 * G = 0 := by
      have := kill 1 (Or.inl rfl) (by rw [h])
      simpa using this
    rw [hsplit, h1, zero_sub, h]
    conv_rhs => rw [hB, h1, zero_add]
    simp

/-- **Lemma 15.7 in operator form for Clifford circuits on encoded inputs**: for any two good
fault paths of the level-`L` input tower, the decoded Gram form of their fault runs from the
encoded inputs `ψ` and `φ` is a constant `κ` (independent of `ψ`, `φ` and the record) times the
ideal one `∑_{m ↦ r} ⟨K_m ψ, K_m φ⟩`. The input need not be a stabilizer state. -/
theorem gram_runsI (hΦ : cbadI C L Φ = ∅) (hΦ' : cbadI C L Φ' = ∅)
    (hM : M ∈ Frames (towerI C L) Φ) (hM' : M' ∈ Frames (towerI C L) Φ') :
    ∃ κ : ℂ, ∀ (ψ φ : (C.Q → F2) → ℂ) (r : C.L → Bool),
      gramQ (recI C L) (runI C L M ψ) (runI C L M' φ) r = κ * (star ψ ⬝ᵥ (gE C r *ᵥ φ)) := by
  set κ := gT C L M M' 0 0
  have hT := gT_eq hΦ hΦ' hM hM'
  have hmat : gB C L M M' = fun r => κ • gE C r := by
    refine eq_of_chiR_smul fun a => ?_
    simp only [smul_comm _ κ, ← smul_sum, sum_chiR_gE]
    rcases hW : C.heis 0 a with _ | w₀
    · rw [sum_chiR_gB_dead hΦ hΦ' hM hM' a hW]
      simp [pmatO]
    · have hWh : (pmatO (C.heis 0 a))ᴴ = pmatO (C.heis 0 a) := heis_conjTranspose C a
      have hWW : pmatO (C.heis 0 a) * pmatO (C.heis 0 a) = 1 := by
        rw [hW] at hWh ⊢
        exact pmat4_mul_self_of_herm hWh
      rw [← hW]
      calc ∑ r, (chiR a r : ℂ) • gB C L M M' r = ∑ r, pmatO (C.heis 0 a) * gB C L M M' r :=
            sum_congr rfl fun r _ => (mul_gB_live hΦ a hM hWh hWW r).symm
        _ = pmatO (C.heis 0 a) * gT C L M M' := by rw [gT, Matrix.mul_sum]
        _ = κ • pmatO (C.heis 0 a) := by rw [hT, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨κ, fun ψ φ r => ?_⟩
  rw [gram_eq_gB, hmat, smul_mulVec, dotProduct_smul, smul_eq_mul]

end Main

end QIn
