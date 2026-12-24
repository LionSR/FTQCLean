/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.KitReduce
import FTQCLean.FT.MFGeneral.Agree
import FTQCLean.FT.MFUniversal.GadCoh
/-!
# The EC gadgets of a kit from their runs (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291), with Definitions 10.17 and 10.18. The EC gadget of a
qubit satisfies the ECRP and the ECCP if every run with `s` faults maps every state to encoded
states that pass the filter `s`, and encoded states with few errors to encodings of the same
logical state (`KitCode.isECb_of_runs`). The EC gadget of a bit consists of rounds of votes of
its copies (`KitCode.isECd_of_rounds`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.17, 10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun BlockCode EnvSlice

/-- **ECRP and ECCP up to operators diagonal in the logical basis for blocks with
environments** (Gottesman, Theorem 10.1 for EC gadgets): an operator all of whose environment
slices have these properties for `Q` has them for the code with environments. -/
theorem BlockCode.isECd_envExt {Y Lb Rb E : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb]
    [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] [Fintype E] [DecidableEq E]
    {Q : BlockCode Y Lb Rb} {t : ℕ} (e₀ : E) {N : Matrix (Y × E) (Y × E) ℂ} {s : ℕ}
    (h : ∀ u u' : E, Q.IsECd t (esl u u' N) s) : (Q.envExt E e₀).IsECd t N s := by
  have hX : ∀ (u u' : E) (C : Matrix (Lb × Rb) (Lb × Rb) ℂ),
      esl u u' ((Q.D ⊗ₖ (1 : Matrix E E ℂ)) * N * ((Q.D)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) *
        (C ⊗ₖ (1 : Matrix E E ℂ))) = Q.D * esl u u' N * (Q.D)ᴴ * C := by
    intro u u' C
    simp only [esl_mul_kron_one, esl_kron_one_mul]
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · rw [conj_D_envExt, one_kronecker_filt_envExt, submatrix_mul_equiv]
    congr 1
    refine esl_ext fun u u' => ?_
    rw [esl_kron_one_mul]
    simp only [esl_mul_kron_one, esl_kron_one_mul]
    exact (h u u').ecrp hs
  · choose A hA using fun u u' => (h u u').eccp r hr
    refine ⟨fun l => Matrix.of fun q q' => A q.2 q'.2 l q.1 q'.1, ?_⟩
    rw [conj_D_envExt, one_kronecker_filt_envExt, submatrix_mul_equiv]
    ext ⟨x, ρ, u⟩ ⟨x', ρ', u'⟩
    have h1 := congrFun (congrFun (hA u u') (x, ρ)) (x', ρ')
    rw [← hX, Matrix.sum_apply] at h1
    rw [Matrix.sum_apply]
    exact h1

namespace KitCode

/-! ### Encoded states of one block -/

section Enc

variable {A Lb Rq : Type} [Fintype A] [DecidableEq A] [Fintype Lb] [DecidableEq Lb] [Fintype Rq]
  [DecidableEq Rq] (Cq : BlockCode (A → F2) Lb Rq)

/-- **The encoding of the logical basis states of one block with the syndrome `ρ`** (Gottesman,
Definition 10.8). -/
def enc1 (ρ : Rq) : Matrix (A → F2) Lb ℂ := Matrix.of fun q l => star (Cq.D (l, ρ) q)

/-- **The logical operators of `𝓛` on one block followed by encodings with syndromes that pass
the filter `s`**, and their combinations. -/
def outs1 (pass : ℕ → Rq → Prop) (s : ℕ) (𝓛 : Set (Matrix Lb Lb ℂ)) :
    Submodule ℂ (Matrix (A → F2) Lb ℂ) :=
  Submodule.span ℂ {N | ∃ ρ, pass s ρ ∧ ∃ K ∈ 𝓛, N = enc1 Cq ρ * K}

/-- Decoding an encoded operator on one block. -/
theorem sum_D_mul_enc1_mul (ρ : Rq) (K : Matrix Lb Lb ℂ) (u : Lb × Rq) (l : Lb) :
    ∑ q, Cq.D u q * (enc1 Cq ρ * K) q l = if u.2 = ρ then K u.1 l else 0 := by
  have h1 : ∀ m, ∑ q, Cq.D u q * enc1 Cq ρ q m = if u = (m, ρ) then 1 else 0 := fun m => by
    have h := congrFun (congrFun Cq.D_unitary u) (m, ρ)
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  have h2 : ∑ q, Cq.D u q * (enc1 Cq ρ * K) q l =
      ∑ m, (∑ q, Cq.D u q * enc1 Cq ρ q m) * K m l := by
    simp only [Matrix.mul_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [h2]
  simp only [h1, Prod.ext_iff]
  rw [sum_eq_single u.1 (fun m _ hm => by
    rw [ite_eq_right fun h => hm h.1.symm, zero_mul]) fun h => absurd (mem_univ _) h]
  by_cases h : u.2 = ρ <;> simp [h]

end Enc

variable {A Bt P Rq : Type} [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt]
  [Fintype P] [Fintype Rq] [DecidableEq Rq]
variable (cp : P ↪ Bt) (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq)

/-! ### The EC gadget of a qubit -/

/-- The qubits of one block. -/
abbrev qwX (A Bt : Type) : A ↪ A ⊕ Bt := Function.Embedding.inl

/-- The value of the bits of a block that holds a qubit. -/
def qval (y : Bt → F2) : A ⊕ Bt → F2 := Sum.elim (fun _ => 0) y

/-- **The decoded entries of an operator on a block that holds a qubit.** -/
theorem qubitCode_conj_apply (N : Matrix (A ⊕ Bt → F2) (A ⊕ Bt → F2) ℂ) (l' l : F2)
    (ρ' ρ : Rq × (Bt → F2)) :
    ((qubitCode (Bt := Bt) Cq).D * N * ((qubitCode (Bt := Bt) Cq).D)ᴴ) (l', ρ') (l, ρ) =
      ∑ q, Cq.D (l', ρ'.1) q *
        (bsl (qwX A Bt) (qval ρ'.2) (qval ρ.2) N * enc1 Cq ρ.1) q l := by
  have hext : ∀ (q : A → F2) (y : Bt → F2),
      Function.extend (qwX A Bt) q (qval y) = Sum.elim q y := fun q y => by
    funext x
    cases x with
    | inl a => exact ext_qw (qw := qwX A Bt) q _ a
    | inr b => exact ext_off (qw := qwX A Bt) _ _ fun a h => Sum.inl_ne_inr h
  have hsum : ∀ (u : F2 × (Rq × (Bt → F2))) (f : (A ⊕ Bt → F2) → ℂ),
      ∑ σ, (qubitCode Cq).D u σ * f σ = ∑ q, Cq.D (u.1, u.2.1) q * f (Sum.elim q u.2.2) := by
    intro u f
    rw [← (Equiv.sumArrowEquivProdArrow A Bt F2).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single u.2.2 (fun y _ hy => ?_) fun h => absurd (mem_univ _) h]
    · rw [qubitCode_D_apply]
      exact congrArg (· * _) (ite_eq_left rfl)
    · rw [qubitCode_D_apply]
      exact mul_eq_zero_of_left (ite_eq_right fun h => hy h.symm) _
  have h2 : ∀ σ', (N * ((qubitCode (Bt := Bt) Cq).D)ᴴ) σ' (l, ρ) =
      ∑ q, N σ' (Sum.elim q ρ.2) * star (Cq.D (l, ρ.1) q) := fun σ' => by
    have h := congrArg star (hsum (l, ρ) fun σ => star (N σ' σ))
    simp only [star_sum, star_mul', star_star] at h
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply]
    refine (sum_congr rfl fun σ _ => mul_comm _ _).trans (h.trans ?_)
    exact sum_congr rfl fun σ _ => mul_comm _ _
  rw [Matrix.mul_assoc, Matrix.mul_apply, hsum (l', ρ')]
  refine sum_congr rfl fun q' _ => ?_
  rw [h2, Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [bsl, of_apply, hext, hext]
  rfl

/-- The entries of a product with a diagonal filter on the left. -/
theorem one_kron_diagonal_mul_apply {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : β → ℂ) (M : Matrix (α × β) γ ℂ) (x : α × β) (y : γ) :
    (((1 : Matrix α α ℂ) ⊗ₖ diagonal f) * M) x y = f x.2 * M x y := by
  rw [← diagonal_one, diagonal_kronecker_diagonal, diagonal_mul, one_mul]

/-- The entries of a product with a diagonal filter on the right. -/
theorem mul_one_kron_diagonal_apply {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : β → ℂ) (M : Matrix γ (α × β) ℂ) (x : γ) (y : α × β) :
    (M * ((1 : Matrix α α ℂ) ⊗ₖ diagonal f)) x y = M x y * f y.2 := by
  rw [← diagonal_one, diagonal_kronecker_diagonal, mul_diagonal, one_mul]

/-- **The runs of the EC gadget `L` of a qubit are correct with at most `t` faults** (Gottesman,
Definitions 10.17, 10.18): a run with `s` faults maps every state to encoded states that pass
the filter `s`, and encoded states that pass the filter `r`, `r + s ≤ t`, to encodings of the
same logical state. -/
def ECRunsOK (pass : ℕ → Rq → Prop) (t : ℕ) (L : List (WLoc (A ⊕ Bt))) : Prop :=
  ∀ s ≤ t, ∀ z z', IsCl (qwX A Bt) z → ∀ B, WRun (qwX A Bt) L s z z' B → ∀ ρ,
    B * enc1 Cq ρ ∈ outs1 Cq pass s Set.univ ∧
      ∀ r, r + s ≤ t → pass r ρ → B * enc1 Cq ρ ∈ outs1 Cq pass s {1}

/-- **An operator whose blocks are combinations of runs of an EC gadget satisfies the ECRP and
the ECCP** (Gottesman, Definitions 10.17, 10.18, with Section 15.3.1). -/
theorem isECb_of_runs {pass : ℕ → Rq → Prop} [∀ r x, Decidable (pass r x)]
    (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0)
    (hmono : ∀ r r' x, r ≤ r' → pass r x → pass r' x) {t s : ℕ} {L : List (WLoc (A ⊕ Bt))}
    (hL : ECRunsOK Cq pass t L) {N : Matrix (A ⊕ Bt → F2) (A ⊕ Bt → F2) ℂ}
    (hN : ∀ z z', IsCl (qwX A Bt) z → IsCl (qwX A Bt) z' → bsl (qwX A Bt) z' z N ∈
      Submodule.span ℂ {B | ∃ s' ≤ s, WRun (qwX A Bt) L s' z z' B}) :
    (qubitCode (Bt := Bt) Cq).IsECb t N s := by
  have hcl : ∀ y : Bt → F2, IsCl (qwX A Bt) (qval y) := fun y a => rfl
  -- a property of the columns that holds for combinations of the operators of runs
  have hspan : ∀ (𝓛 : Set (Matrix F2 F2 ℂ)) (ρ : Rq) (y' y : Bt → F2),
      (∀ s' ≤ s, ∀ B, WRun (qwX A Bt) L s' (qval y) (qval y') B →
        B * enc1 Cq ρ ∈ outs1 Cq pass s 𝓛) →
      bsl (qwX A Bt) (qval y') (qval y) N * enc1 Cq ρ ∈ outs1 Cq pass s 𝓛 := by
    intro 𝓛 ρ y' y h
    have hle : Submodule.span ℂ {B | ∃ s' ≤ s, WRun (qwX A Bt) L s' (qval y) (qval y') B} ≤
        (outs1 Cq pass s 𝓛).comap (mulRightLinearMap _ ℂ (enc1 Cq ρ)) :=
      Submodule.span_le.2 fun B ⟨s', hs', hB⟩ => h s' hs' B hB
    exact hle (hN _ _ (hcl _) (hcl _))
  have hmono' : ∀ {s'} (𝓛 : Set (Matrix F2 F2 ℂ)), s' ≤ s →
      outs1 Cq pass s' 𝓛 ≤ outs1 Cq pass s 𝓛 := fun 𝓛 hs' => by
    refine Submodule.span_mono ?_
    rintro _ ⟨ρ, hρ, K, hK, rfl⟩
    exact ⟨ρ, hmono _ _ _ hs' hρ, K, hK, rfl⟩
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · rw [qubitCode_filt hf]
    ext ⟨l', ρ'⟩ ⟨l, ρ⟩
    rw [one_kron_diagonal_mul_apply]
    split_ifs with hp
    · exact one_mul _
    rw [zero_mul, qubitCode_conj_apply]
    have h1 := hspan Set.univ ρ.1 ρ'.2 ρ.2 fun s' hs' B hB =>
      hmono' _ hs' (hL s' (hs'.trans hs) _ _ (hcl _) B hB ρ.1).1
    generalize bsl (qwX A Bt) (qval ρ'.2) (qval ρ.2) N * enc1 Cq ρ.1 = K at h1 ⊢
    symm
    induction h1 using Submodule.span_induction with
    | mem K hK =>
      obtain ⟨ρ₁, hρ₁, K, -, rfl⟩ := hK
      rw [sum_D_mul_enc1_mul]
      refine ite_eq_right fun h => hp ?_
      rw [show ρ'.1 = ρ₁ from h]
      exact hρ₁
    | zero => simp
    | add K K' _ _ h h' =>
      simp only [Matrix.add_apply, mul_add, sum_add_distrib, h, h', add_zero]
    | smul c K _ h =>
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← mul_zero c, ← h, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  · rw [qubitCode_filt hf]
    refine ⟨Matrix.of fun ρ' ρ =>
      ((qubitCode (Bt := Bt) Cq).D * N * ((qubitCode (Bt := Bt) Cq).D)ᴴ) (0, ρ') (0, ρ) *
      if pass r ρ.1 then 1 else 0, ?_⟩
    ext ⟨l', ρ'⟩ ⟨l, ρ⟩
    rw [mul_one_kron_diagonal_apply, kroneckerMap_apply, of_apply, qubitCode_conj_apply,
      qubitCode_conj_apply, Matrix.one_apply]
    by_cases hp : pass r ρ.1
    swap
    · rw [ite_eq_right hp, mul_zero, mul_zero, mul_zero]
    rw [ite_eq_left hp, mul_one, mul_one, ite_mul, one_mul, zero_mul]
    have h1 := hspan {1} ρ.1 ρ'.2 ρ.2 fun s' hs' B hB =>
      hmono' _ hs' ((hL s' (by omega) _ _ (hcl _) B hB ρ.1).2 r (by omega) hp)
    generalize bsl (qwX A Bt) (qval ρ'.2) (qval ρ.2) N * enc1 Cq ρ.1 = K at h1 ⊢
    induction h1 using Submodule.span_induction generalizing l' l with
    | mem K hK =>
      obtain ⟨ρ₁, -, K, rfl, rfl⟩ := hK
      rw [sum_D_mul_enc1_mul, sum_D_mul_enc1_mul, Matrix.one_apply, Matrix.one_apply_eq]
      split_ifs <;> rfl
    | zero => simp
    | add K K' _ _ h h' =>
      simp only [Matrix.add_apply, mul_add, sum_add_distrib]
      rw [h l' l, h' l' l]
      split_ifs <;> simp
    | smul c K _ h =>
      have hc : ∀ (u : F2 × Rq) l, ∑ q, Cq.D u q * (c • K) q l = c * ∑ q, Cq.D u q * K q l :=
        fun u l => by
          rw [mul_sum]
          exact sum_congr rfl fun q _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
      rw [hc, hc, h l' l, mul_ite, mul_zero]

/-- **The noisy EC gadget of a qubit** satisfies the ECRP and the ECCP if its runs are correct
(Gottesman, Definitions 10.17, 10.18, with Section 15.3.1). -/
theorem isECb_chain {pass : ℕ → Rq → Prop} [∀ r x, Decidable (pass r x)]
    (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0)
    (hmono : ∀ r r' x, r ≤ r' → pass r x → pass r' x) {t : ℕ} {L : List (WLoc (A ⊕ Bt))}
    (hL : ECRunsOK Cq pass t L) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : A ⊕ Bt → Eb)
    (f : ℕ → KFam ((A ⊕ Bt → F2) × (A ⊕ Bt → Eb))) (a0 N : ℕ) (hN : L.length ≤ N)
    (F : Finset ℕ)
    (hloc : ∀ l < N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (L.getD l (WLoc.idle ∅)).supp)
    (hid : ∀ l < N, l ∉ F → KFam.CohIdealOn (L.getD l (WLoc.idle ∅)).fam (f (a0 + l)))
    (p : (KFam.chain f a0 N).idx) :
    ((qubitCode (Bt := Bt) Cq).envExt (A ⊕ Bt → Eb) e₀).IsECb t ((KFam.chain f a0 N).op p)
      F.card :=
  isECb_envExt _ e₀ fun u u' => isECb_of_runs Cq hf hmono hL fun _ _ hz hz' =>
    bsl_esl_chain_mem L f a0 N hN F hloc hid p u u' hz hz'

/-! ### The EC gadget of a bit -/

/-- No wire of the block of a bit is a qubit. -/
abbrev qwE (V : Type) : Empty ↪ V := Function.Embedding.ofIsEmpty

/-- **Rounds of votes of the copies of a bit satisfy the ECRP, and the ECCP up to operators
diagonal in the logical basis** (Gottesman, Definitions 10.17, 10.18, with Section 15.3.1). -/
theorem isECd_of_rounds {t s n : ℕ} (ht : 2 * t < Fintype.card P) (hn : t < n)
    (w : VoteWires P (qwE (A ⊕ Bt))) (hw : ∀ i, w.o i = .inr (cp i))
    {N : Matrix (A ⊕ Bt → F2) (A ⊕ Bt → F2) ℂ}
    (hN : ∀ z z', IsCl (qwE (A ⊕ Bt)) z → IsCl (qwE (A ⊕ Bt)) z' →
      bsl (qwE (A ⊕ Bt)) z' z N ∈
        Submodule.span ℂ {B | ∃ s' ≤ s, WRun (qwE (A ⊕ Bt)) (w.rounds n) s' z z' B}) :
    (bitCode cp hP Cq).IsECd t N s := by
  have hentry : ∀ u' u, ((bitCode cp hP Cq).D * N * ((bitCode cp hP Cq).D)ᴴ) u' u =
      N (bitVal cp hP Cq u') (bitVal cp hP Cq u) := by
    intro u' u
    change ((1 : Matrix (A ⊕ Bt → F2) (A ⊕ Bt → F2) ℂ).submatrix (bitVal cp hP Cq)
      (Equiv.refl _) * N * ((1 : Matrix (A ⊕ Bt → F2) (A ⊕ Bt → F2) ℂ).submatrix
        (bitVal cp hP Cq) (Equiv.refl _))ᴴ) u' u = _
    rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_id_id N,
      show (id : (A ⊕ Bt → F2) → _) = Equiv.refl _ from rfl, submatrix_mul_equiv,
      submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one]
    rfl
  have hwr : ∀ z b, (w.wrong z b).card = wrongAt cp z b := fun z b => by
    refine congrArg card (filter_congr fun i _ => ?_)
    rw [hw]
    rfl
  -- a nonzero entry is the entry of a run
  have hrun : ∀ z' z, N z' z ≠ 0 → ∃ s' ≤ s, (s' ≤ t → (∀ b, wrongAt cp z b + s' ≤ t →
      wrongAt cp z' b ≤ s') ∧ ∃ b, wrongAt cp z' b ≤ s') := by
    intro z' z h0
    by_contra hcon
    refine h0 ?_
    have h1 := hN z z' (fun a => a.elim) fun a => a.elim
    have h2 : bsl (qwE (A ⊕ Bt)) z' z N = 0 := by
      refine Submodule.span_induction (p := fun K _ => K = 0) (fun B hB => ?_) rfl
        (fun _ _ _ _ h h' => by rw [h, h', add_zero]) (fun c _ _ h => by rw [h, smul_zero]) h1
      obtain ⟨s', hs', hB⟩ := hB
      refine absurd ⟨s', hs', fun hst => ?_⟩ hcon
      obtain ⟨-, -, g, a⟩ := w.of_rounds ht (fun a => a.elim) hst hB
      simp only [hwr] at g a
      refine ⟨fun b hb => (g b hb).trans ?_, a (by omega)⟩
      rw [ite_eq_right (by omega), zero_add]
    have h3 := congrFun (congrFun h2 default) default
    rw [bsl, of_apply, Function.extend_of_isEmpty, Function.extend_of_isEmpty] at h3
    exact h3
  have hbit : ∀ {z : A ⊕ Bt → F2} {b s'}, s' ≤ s → s ≤ t → wrongAt cp z b ≤ s' →
      maj (copies cp z) = b :=
    fun hs' hst h => maj_of_wrongAt cp (by omega)
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · change (1 : Matrix F2 F2 ℂ) ⊗ₖ (diagonal fun ρ => if synWt cp hP Cq ρ ≤ s then 1 else 0) *
      _ = _
    ext ⟨l', ρ'⟩ ⟨l, ρ⟩
    rw [one_kron_diagonal_mul_apply]
    split_ifs with hp
    · exact one_mul _
    rw [zero_mul, hentry]
    by_contra h0
    obtain ⟨s', hs', h1⟩ := hrun _ _ (Ne.symm h0)
    obtain ⟨-, b, hb⟩ := h1 (hs'.trans hs)
    have h2 := hbit hs' hs hb
    rw [maj_bitVal] at h2
    subst h2
    rw [wrongAt_bitVal] at hb
    exact hp (hb.trans hs')
  · refine ⟨fun l => Matrix.of fun ρ' ρ => ((bitCode cp hP Cq).D * N * ((bitCode cp hP Cq).D)ᴴ)
      (l, ρ') (l, ρ) * if synWt cp hP Cq ρ ≤ r then 1 else 0, ?_⟩
    change _ * (1 : Matrix F2 F2 ℂ) ⊗ₖ (diagonal fun ρ => if synWt cp hP Cq ρ ≤ r then 1 else 0) =
      _
    ext ⟨l', ρ'⟩ ⟨l, ρ⟩
    rw [mul_one_kron_diagonal_apply, Matrix.sum_apply]
    simp only [kroneckerMap_apply, of_apply, Matrix.single_apply]
    by_cases hl : l' = l
    · subst hl
      rw [sum_eq_single l' (fun b _ hb => by rw [ite_eq_right fun h => hb h.1, zero_mul])
        fun h => absurd (mem_univ _) h]
      exact ((congrArg (· * _) (ite_eq_left ⟨rfl, rfl⟩)).trans (one_mul _)).symm
    · rw [sum_eq_zero fun b _ => by rw [ite_eq_right fun h => hl (h.1.symm.trans h.2), zero_mul]]
      split_ifs with hp
      swap
      · exact mul_zero _
      rw [mul_one, hentry]
      by_contra h0
      obtain ⟨s', hs', h1⟩ := hrun _ _ h0
      have h2 := (h1 (by omega)).1 l (by rw [wrongAt_bitVal]; omega)
      have h3 := hbit hs' (by omega) h2
      rw [maj_bitVal] at h3
      exact hl h3

/-- **The noisy EC gadget of a bit** made of more than `t` rounds of votes of its copies
satisfies the ECRP, and the ECCP up to operators diagonal in the logical basis (Gottesman,
Definitions 10.17, 10.18, with Section 15.3.1). -/
theorem isECd_chain {t n : ℕ} (ht : 2 * t < Fintype.card P) (hn : t < n)
    (w : VoteWires P (qwE (A ⊕ Bt))) (hw : ∀ i, w.o i = .inr (cp i))
    {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : A ⊕ Bt → Eb)
    (f : ℕ → KFam ((A ⊕ Bt → F2) × (A ⊕ Bt → Eb))) (a0 N : ℕ)
    (hN : (w.rounds n).length ≤ N) (F : Finset ℕ)
    (hloc : ∀ l < N, ∀ x,
      IsBlockLocal ((f (a0 + l)).op x) ((w.rounds n).getD l (WLoc.idle ∅)).supp)
    (hid : ∀ l < N, l ∉ F →
      KFam.CohIdealOn ((w.rounds n).getD l (WLoc.idle ∅)).fam (f (a0 + l)))
    (p : (KFam.chain f a0 N).idx) :
    ((bitCode cp hP Cq).envExt (A ⊕ Bt → Eb) e₀).IsECd t ((KFam.chain f a0 N).op p) F.card :=
  isECd_envExt e₀ fun u u' => isECd_of_rounds cp hP Cq ht hn w hw fun _ _ hz hz' =>
    bsl_esl_chain_mem _ f a0 N hN F hloc hid p u u' hz hz'

end KitCode

end HilbertMB
