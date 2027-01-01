/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Steane.FTEC

/-!
# The locations of the Steane EC gadget with verified ancillas are projective instruments

The ideal channels of a `HilbertStrip.ChCircuit` must be projective instruments
(`KFam.IsProj`, the field `gate_proj`). This file proves it for every location of the Steane EC
gadget of `FTQCLean.FT.ExRec.Hilbert.Steane.ECChannel` and of the gadget with verified ancillas of
`FTQCLean.FT.ExRec.Hilbert.Steane.FTEC`, and deduces trace preservation of the gadget.

## Main results

* `isProj_of_diag`, `isProj_mul_unitary`: criteria (the operators `G k† G k` are indicators of a
  partition of the basis states; a projective instrument after a unitary).
* `isProj_prep`, `nrmz_norm`: preparing a block in a normalized state.
* `isProj_zmeas`: a `Z` measurement written into seven dephased registers; `measOp_eq`: an `X`
  measurement is a `Z` measurement after a Hadamard.
* `cxOp_unitary`, `vcorrOp_unitary`, `corrOp_unitary`, `hAt_mul_self`: the unitary locations.
* `isProj_ecGate` (**the `37` locations of the Steane EC gadget are projective instruments**),
  `isProj_vGate`, `isProj_ftGate` (the `118` locations of the gadget with verified ancillas),
  `isProj_liftK` (placing on a subset of the qubits).
* `FTReal.isTP_gad`: a realization whose faulty locations are trace preserving is trace
  preserving.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 10.5, 10.6.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace SteaneCh

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 HilbertStrip EnvSlice

/-! ### Criteria -/

section Criteria

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **A diagonal criterion for projective instruments**: the operators `G k† G k` are the
indicators of predicates `p k`, every basis state satisfies exactly one of them, and every
predicate is satisfiable. -/
theorem isProj_of_diag (G : KFam X) (p : G.idx → X → Prop) [∀ k x, Decidable (p k x)]
    (hG : ∀ k, (G.op k)ᴴ * G.op k = Matrix.diagonal fun x => if p k x then 1 else 0)
    (huniq : ∀ x, ∃! k, p k x) (hne : ∀ k, ∃ x, p k x) : G.IsProj where
  tp := by
    change ∑ k, (G.op k)ᴴ * G.op k = 1
    simp only [hG]
    ext x y
    rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨k, hk, hu⟩ := huniq x
      simp only [diagonal_apply_eq, ite_true]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [ite_eq_right (fun h => hk' (hu k' h))])
        (fun h => absurd (mem_univ _) h), ite_eq_left hk]
    · simp [hxy]
  ne k h0 := by
    obtain ⟨x, hx⟩ := hne k
    have h := hG k
    rw [h0, Matrix.mul_zero] at h
    have := congrFun (congrFun h x) x
    simp [hx] at this
  orth a b hab := by
    rw [hG, hG, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    funext x
    by_cases ha : p a x
    · by_cases hb : p b x
      · exact absurd ((huniq x).unique ha hb) hab
      · simp [hb]
    · simp [ha]

/-- **A projective instrument followed by nothing, preceded by a unitary**, is a projective
instrument. -/
theorem isProj_mul_unitary {G : KFam X} (hG : G.IsProj) {U : Matrix X X ℂ} (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) : (⟨G.idx, fun k => G.op k * U⟩ : KFam X).IsProj where
  tp := by
    change ∑ k, (G.op k * U)ᴴ * (G.op k * U) = 1
    simp only [conjTranspose_mul]
    have : ∀ k, Uᴴ * (G.op k)ᴴ * (G.op k * U) = Uᴴ * ((G.op k)ᴴ * G.op k) * U := fun k => by
      simp only [Matrix.mul_assoc]
    simp only [this, ← Finset.sum_mul, ← Finset.mul_sum]
    have htp : ∑ i, (G.op i)ᴴ * G.op i = 1 := hG.tp
    rw [htp, Matrix.mul_one, hU]
  ne k h := by
    apply hG.ne k
    change G.op k * U = 0 at h
    have := congrArg (· * Uᴴ) h
    simp only [Matrix.mul_assoc, hU', Matrix.mul_one, Matrix.zero_mul] at this
    exact this
  orth a b hab := by
    change (G.op a * U)ᴴ * (G.op a * U) * ((G.op b * U)ᴴ * (G.op b * U)) = 0
    simp only [conjTranspose_mul]
    have e : Uᴴ * (G.op a)ᴴ * (G.op a * U) * (Uᴴ * (G.op b)ᴴ * (G.op b * U)) =
        Uᴴ * ((G.op a)ᴴ * G.op a * ((G.op b)ᴴ * G.op b)) * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
    rw [e, hG.orth a b hab, Matrix.mul_zero, Matrix.zero_mul]

end Criteria

/-! ### Diagonal operators on the register -/

theorem piKron_diagonal {ι : Type} [Fintype ι] (f : ι → F2 → ℂ) :
    (piKron fun i => Matrix.diagonal (f i)) = Matrix.diagonal fun σ : ι → F2 => ∏ i, f i (σ i) := by
  classical
  ext σ τ
  rw [piKron_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [diagonal_apply_ne _ h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

theorem kr_diagonal (f : V → ℂ) (g : Rg → ℂ) :
    kr (Matrix.diagonal f) (Matrix.diagonal g) =
      Matrix.diagonal fun σ : Reg => f (σ ∘ Sum.inl) * g (σ ∘ Sum.inr) := by
  ext σ τ
  rw [kr_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [diagonal_apply_ne _ h]
    by_cases h1 : σ ∘ Sum.inl = τ ∘ Sum.inl
    · have h2 : σ ∘ Sum.inr ≠ τ ∘ Sum.inr := fun h2 => h (by
        rw [← Sum.elim_comp_inl_inr σ, ← Sum.elim_comp_inl_inr τ, h1, h2])
      rw [diagonal_apply_ne _ h2, mul_zero]
    · rw [diagonal_apply_ne _ h1, zero_mul]

theorem hZ_eq_diagonal (m : F2) : hZ m = Matrix.diagonal fun a => if a = m then 1 else 0 := by
  ext a b
  simp only [hZ, Matrix.of_apply, diagonal_apply]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

theorem hZ_conj_mul (m : F2) : (hZ m)ᴴ * hZ m = hZ m := by
  rw [hZ_eq_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases h : a = m <;> simp [h]

theorem wrF_conj_mul (m r0 : F2) : (wrF m r0)ᴴ * wrF m r0 = hZ r0 := by
  ext a b
  simp only [wrF, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, hZ]
  rw [Finset.sum_eq_single m (fun c _ hc => by simp [hc]) (fun h => absurd (mem_univ _) h)]
  by_cases ha : a = r0 <;> by_cases hb : b = r0 <;> simp [ha, hb]

/-! ### Preparations -/

theorem resetV_conj_mul (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2)
    (hζ : ∑ a, star (ζ a) * ζ a = 1) :
    (resetV c ζ x)ᴴ * resetV c ζ x =
      Matrix.diagonal fun v : V => if (fun i => v (c, i)) = x then 1 else 0 := by
  ext v v'
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, resetV, Matrix.of_apply]
  have hsum : ∀ g : V → ℂ, (∀ w, g w ≠ 0 → ∀ q : Fin 3 × Fin 7, q.1 ≠ c → w q = v q) →
      ∑ w, g w = ∑ a, g (setB c v a) := by
    intro g hg
    have hinj : Function.Injective fun a => setB c v a := fun a a' h => funext fun i => by
      have := congrFun h (c, i)
      simpa [setB] using this
    rw [← Finset.sum_image (s := univ) (g := fun a => setB c v a) (f := g)
      (fun a _ a' _ h => hinj h)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
    by_contra h
    refine hw (Finset.mem_image.2 ⟨fun i => w (c, i), mem_univ _, funext fun q => ?_⟩)
    by_cases hq : q.1 = c
    · simp only [setB, ite_eq_left hq]
      obtain ⟨c', i⟩ := q
      simp only at hq
      subst hq
      rfl
    · simp only [setB, ite_eq_right hq]
      exact (hg w h q hq).symm
  rw [hsum _ (fun w hw q hq => by
    by_contra hne
    apply hw
    rw [ite_eq_right (fun h => hne (h.2 q hq)), star_zero, zero_mul])]
  have hsetB : ∀ a, (fun i => setB c v a (c, i)) = a := fun a => funext fun i => by simp [setB]
  have hoff : ∀ a (q : Fin 3 × Fin 7), q.1 ≠ c → setB c v a q = v q := fun a q hq => by
    simp [setB, hq]
  by_cases h : v = v' ∧ (fun i => v (c, i)) = x
  · obtain ⟨rfl, hx⟩ := h
    rw [diagonal_apply_eq, ite_eq_left hx]
    rw [← hζ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ite_eq_left ⟨hx, fun q hq => hoff a q hq⟩, hsetB]
  · rw [Finset.sum_eq_zero fun a _ => ?_]
    · by_cases hvv : v = v'
      · subst hvv
        rw [diagonal_apply_eq, ite_eq_right (fun h' => h ⟨rfl, h'⟩)]
      · rw [diagonal_apply_ne _ hvv]
    · by_cases h1 : (fun i => v (c, i)) = x ∧ ∀ q : Fin 3 × Fin 7, q.1 ≠ c → setB c v a q = v q
      · by_cases h2 : (fun i => v' (c, i)) = x ∧ ∀ q : Fin 3 × Fin 7, q.1 ≠ c →
            setB c v a q = v' q
        · exfalso
          apply h
          refine ⟨funext fun q => ?_, h1.1⟩
          by_cases hq : q.1 = c
          · obtain ⟨c', i⟩ := q
            simp only at hq
            subst hq
            exact (congrFun h1.1 i).trans (congrFun h2.1 i).symm
          · exact (h1.2 q hq).symm.trans (h2.2 q hq)
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, star_zero, zero_mul]

-- Mathlib's `Real.lt`/`Real.le` unfold to Cauchy sequences; keep them opaque so that checking
-- the positivity of a finite sum does not evaluate it.
attribute [local irreducible] Real.instLT Real.instLE in
theorem nrmz_norm {ζ : (Fin 7 → F2) → ℂ} (hζ : ∃ a, ζ a ≠ 0) :
    ∑ a, star (nrmz ζ a) * nrmz ζ a = 1 := by
  set S := ∑ x, Complex.normSq (ζ x)
  have hS : 0 < S := by
    obtain ⟨a, ha⟩ := hζ
    exact lt_of_lt_of_le (Complex.normSq_pos.2 ha)
      (Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (ζ x)) (mem_univ a))
  have hc : star (((Real.sqrt S : ℝ) : ℂ)⁻¹) * ((Real.sqrt S : ℝ) : ℂ)⁻¹ = ((S : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hS.le]
  calc ∑ a, star (nrmz ζ a) * nrmz ζ a = ∑ a, ((S : ℂ))⁻¹ * (star (ζ a) * ζ a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [nrmz, Pi.smul_apply, smul_eq_mul, star_mul']
        rw [← hc]
        ring
    _ = ((S : ℂ))⁻¹ * ∑ a, (Complex.normSq (ζ a) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.normSq_eq_conj_mul_self]
        rfl
    _ = 1 := by
        rw [← Complex.ofReal_sum]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hS.ne')

theorem prepOp_conj_mul (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2)
    (hζ : ∑ a, star (ζ a) * ζ a = 1) :
    (prepOp c ζ x)ᴴ * prepOp c ζ x =
      Matrix.diagonal fun σ : Reg => if (fun i => σ (Sum.inl (c, i))) = x then 1 else 0 := by
  rw [prepOp, kr_conjTranspose, kr_mul, resetV_conj_mul c ζ x hζ, conjTranspose_one,
    Matrix.mul_one, ← diagonal_one, kr_diagonal]
  congr 1
  funext σ
  simp

/-- **The preparation of a block in a normalized state is a projective instrument.** -/
theorem isProj_prep (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) (hζ : ∑ a, star (ζ a) * ζ a = 1) :
    (⟨Fin 7 → F2, prepOp c ζ⟩ : KFam Reg).IsProj :=
  isProj_of_diag _ (fun x σ => (fun i => σ (Sum.inl (c, i))) = x)
    (fun x => prepOp_conj_mul c ζ x hζ)
    (fun σ => ⟨fun i => σ (Sum.inl (c, i)), rfl, fun _ h => h.symm⟩)
    (fun x => ⟨Sum.elim (fun q => x q.2) 0, rfl⟩)

theorem zeta0_norm : ∑ a, star (zeta0 a) * zeta0 a = 1 :=
  nrmz_norm ⟨0, by simp [zeroState_css_eq, sxInd, isSx_zero]⟩

theorem zetaP_norm : ∑ a, star (zetaP a) * zetaP a = 1 :=
  nrmz_norm ⟨0, by simp [plusState]⟩

/-! ### Measurements into the records -/

/-- The record of the measurement `t` read by the correction `i`. -/
def qt (t : ℕ) (ht : t < 14) (i : Fin 7) : RIdx := (⟨t / 7, by omega⟩, ⟨t % 7, by omega⟩, i)

theorem idxR_qt (t : ℕ) (ht : t < 14) (i : Fin 7) : idxR (qt t ht i) = t := by
  simp only [idxR, qt]
  omega

theorem eq_qt {t : ℕ} (ht : t < 14) {q : RIdx} (hq : idxR q = t) : q = qt t ht q.2.2 := by
  obtain ⟨a, b, i⟩ := q
  simp only [idxR] at hq
  have ha := a.isLt
  have hb := b.isLt
  simp only [qt, Prod.mk.injEq, and_true]
  exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩

theorem zmeasOp_conj_mul (t : ℕ) (m : F2) (r : Fin 7 → F2) :
    (zmeasOp t m r)ᴴ * zmeasOp t m r = Matrix.diagonal fun σ : Reg =>
      if σ (Sum.inl (sV t)) = m ∧ ∀ q : RIdx, idxR q = t → σ (Sum.inr q) = r q.2.2 then 1
      else 0 := by
  rw [zmeasOp, kr_conjTranspose, kr_mul, piKron_conjTranspose, piKron_mul, piKron_conjTranspose,
    piKron_mul]
  have hA : (fun q : Fin 3 × Fin 7 => (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) (sV t)
      (hZ m) q)ᴴ * Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) (sV t) (hZ m) q) =
      fun q => Matrix.diagonal fun a => if q = sV t then (if a = m then 1 else 0) else 1 := by
    funext q
    by_cases hq : q = sV t
    · subst hq
      rw [Function.update_self, hZ_conj_mul, hZ_eq_diagonal]
      simp
    · rw [Function.update_of_ne hq, conjTranspose_one, Matrix.one_mul, ← diagonal_one]
      simp [hq]
  have hB : (fun q : RIdx => (if idxR q = t then wrF m (r q.2.2) else 1)ᴴ *
      (if idxR q = t then wrF m (r q.2.2) else (1 : Matrix F2 F2 ℂ))) =
      fun q => Matrix.diagonal fun a => if idxR q = t then (if a = r q.2.2 then 1 else 0)
        else 1 := by
    funext q
    by_cases hq : idxR q = t
    · simp only [ite_eq_left hq]
      rw [wrF_conj_mul, hZ_eq_diagonal]
    · simp only [ite_eq_right hq]
      rw [conjTranspose_one, Matrix.one_mul, ← diagonal_one]
  rw [hA, hB, piKron_diagonal, piKron_diagonal, kr_diagonal]
  refine congrArg diagonal ?_
  funext σ
  simp only [Function.comp_apply]
  have h1 : (∏ q : Fin 3 × Fin 7, (if q = sV t then (if σ (Sum.inl q) = m then (1 : ℂ) else 0)
      else 1)) = if σ (Sum.inl (sV t)) = m then 1 else 0 := by
    rw [Finset.prod_eq_single (sV t) (fun q _ hq => by rw [ite_eq_right hq])
      (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
  have h2 : (∏ q : RIdx, (if idxR q = t then (if σ (Sum.inr q) = r q.2.2 then (1 : ℂ) else 0)
      else 1)) = if ∀ q : RIdx, idxR q = t → σ (Sum.inr q) = r q.2.2 then 1 else 0 := by
    rw [Finset.prod_congr rfl (g := fun q => if (idxR q = t → σ (Sum.inr q) = r q.2.2) then
      (1 : ℂ) else 0) (fun q _ => by by_cases hq : idxR q = t <;> simp [hq]), Finset.prod_boole]
    simp
  rw [h1, h2]
  by_cases ha : σ (Sum.inl (sV t)) = m <;> simp [ha]

/-- **A measurement in the `Z` basis written into seven registers is a projective instrument.** -/
theorem isProj_zmeas {t : ℕ} (ht : t < 14) :
    (⟨F2 × (Fin 7 → F2), fun p => zmeasOp t p.1 p.2⟩ : KFam Reg).IsProj := by
  refine isProj_of_diag _ (fun p σ => σ (Sum.inl (sV t)) = p.1 ∧
    ∀ q : RIdx, idxR q = t → σ (Sum.inr q) = p.2 q.2.2) (fun p => zmeasOp_conj_mul t p.1 p.2)
    (fun σ => ⟨(σ (Sum.inl (sV t)), fun i => σ (Sum.inr (qt t ht i))), ⟨rfl, fun q hq => ?_⟩,
      fun p hp => ?_⟩) (fun p => ⟨Sum.elim (Function.update 0 (sV t) p.1)
        (fun q => if idxR q = t then p.2 q.2.2 else 0), by simp, fun q hq => by simp [hq]⟩)
  · conv_lhs => rw [eq_qt ht hq]
  · obtain ⟨m, r⟩ := p
    obtain ⟨h1, h2⟩ := hp
    simp only at h1 h2
    rw [h1]
    congr 1
    funext i
    rw [h2 _ (idxR_qt t ht i)]
    rfl

/-! ### Unitary locations -/

theorem cxOp_unitary {c g : Fin 3} (h : c ≠ g) (k : Fin 7) : (cxOp c g k)ᴴ * cxOp c g k = 1 := by
  rw [cxOp, kr_conjTranspose, cx1_conjTranspose h, conjTranspose_one, kr_mul, cx1_mul_self h,
    Matrix.mul_one, kr_one]

theorem lift0_conjTranspose (g : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    (lift0 g)ᴴ = lift0 gᴴ := by
  ext w v
  simp only [lift0, conjTranspose_apply, Matrix.of_apply]
  by_cases h : b1 v = b1 w ∧ b2 v = b2 w
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), star_zero]

theorem xw_conjTranspose (w : Fin 7 → F2) : (xw w)ᴴ = xw w := by
  ext a b
  simp only [xw, conjTranspose_apply, DepthOne.permM_apply]
  have e : b = a + w ↔ a = b + w := by
    constructor
    · rintro rfl
      rw [add_assoc, F2.vec_add_self, add_zero]
    · rintro rfl
      rw [add_assoc, F2.vec_add_self, add_zero]
  by_cases h : a = b + w
  · rw [ite_eq_left (e.2 h), ite_eq_left h, star_one]
  · rw [ite_eq_right (fun h' => h (e.1 h')), ite_eq_right h, star_zero]

theorem vcorrOp_unitary (i : Fin 7) : (vcorrOp i)ᴴ * vcorrOp i = 1 := by
  rw [vcorrOp, ctrl_conjTranspose, ctrl_mul, ← ctrl_one]
  congr 1
  funext ρ
  rw [lift0_conjTranspose, lift0_mul, xw_conjTranspose, xw_mul_xw, F2.vec_add_self, xw_zero,
    lift0_one]

theorem corrOp_unitary (k : Fin 7) : (corrOp k)ᴴ * corrOp k = 1 := by
  rw [corrOp, ctrl_conjTranspose, ctrl_mul, ← ctrl_one]
  congr 1
  funext ρ
  rw [lift0_conjTranspose, lift0_mul, (Matrix.conjTranspose_mul_of_mem_unitaryGroup
    (Pauli.toMatrix_mem_unitaryGroup _)), lift0_one]

theorem hb_star (m a : F2) : star (hb m a) = hb m a := by
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [hb, sgn_zero, sgn_one, Complex.conj_ofReal]

theorem hadM_conjTranspose : hadMᴴ = hadM := by
  ext a b
  simp only [hadM, conjTranspose_apply, Matrix.of_apply, hb_star, hb_comm]

/-- The Hadamard gate on the qubit `s` of the blocks. -/
noncomputable def hAt (s : Fin 3 × Fin 7) : Matrix Reg Reg ℂ := kr (onQ s hadM) 1

theorem hAt_conjTranspose (s : Fin 3 × Fin 7) : (hAt s)ᴴ = hAt s := by
  rw [hAt, kr_conjTranspose, conjTranspose_one, onQ, piKron_conjTranspose]
  congr 2
  funext q
  by_cases hq : q = s
  · subst hq
    simp [hadM_conjTranspose]
  · simp [Function.update_of_ne hq]

theorem hAt_mul_self (s : Fin 3 × Fin 7) : hAt s * hAt s = 1 := by
  rw [hAt, kr_mul, Matrix.mul_one, onQ_mul_onQ, hadM_mul_self, onQ_one, kr_one]

/-! ### The locations are projective instruments -/

theorem hX_eq (m : F2) : hX m = hZ m * hadM := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single m]
  · simp only [hX, hZ, hadM, Matrix.of_apply]
    by_cases ha : a = m <;> simp [ha]
  · intro c _ hc
    simp [hZ, hc]
  · intro h
    exact absurd (mem_univ _) h

theorem measOp_eq {t : ℕ} (m : F2) (r : Fin 7 → F2) :
    measOp t m r = zmeasOp t m r * (if t < 7 then hAt (sV t) else 1) := by
  by_cases ht : t < 7
  · rw [ite_eq_left ht, measOp, zmeasOp, hAt, kr_mul, Matrix.mul_one, onQ, piKron_mul, mF,
      ite_eq_left ht, hX_eq]
    congr 2
    funext q
    by_cases hq : q = sV t
    · subst hq
      simp
    · simp [Function.update_of_ne hq]
  · rw [ite_eq_right ht, Matrix.mul_one, measOp, zmeasOp, mF, ite_eq_right ht]

theorem isProj_vGate {l : ℕ} (hl : l < 38) : (vGate l).IsProj := by
  by_cases hp : l < 3
  · obtain ⟨c, rfl⟩ : ∃ c : Fin 3, l = c.val := ⟨⟨l, hp⟩, rfl⟩
    rw [vGate_prep]
    exact isProj_prep c zeta0 zeta0_norm
  by_cases hc1 : l < 10
  · obtain ⟨t, rfl⟩ : ∃ t, l = 3 + t := ⟨l - 3, by omega⟩
    rw [vGate_cxB (by omega)]
    exact KFam.isProj_unitFam (cxOp_unitary (by decide) _)
  by_cases hc2 : l < 17
  · obtain ⟨t, rfl⟩ : ∃ t, l = 10 + t := ⟨l - 10, by omega⟩
    rw [vGate_cxC (by omega)]
    exact KFam.isProj_unitFam (cxOp_unitary (by decide) _)
  by_cases hc3 : l < 31
  · obtain ⟨t, rfl⟩ : ∃ t, l = 17 + t := ⟨l - 17, by omega⟩
    rw [vGate_meas (by omega)]
    exact isProj_zmeas (by omega)
  · obtain ⟨t, rfl⟩ : ∃ t, l = 31 + t := ⟨l - 31, by omega⟩
    rw [vGate_corr (by omega)]
    exact KFam.isProj_unitFam (vcorrOp_unitary _)

/-- **The `37` locations of the Steane EC gadget are projective instruments** (the item missing
in `FTQCLean.FT.ExRec.Hilbert.Steane.ECChannel`). -/
theorem isProj_ecGate {l : ℕ} (hl : l < 37) : (ecGate l).IsProj := by
  by_cases h0 : l = 0
  · subst h0
    rw [ecGate_zero]
    exact isProj_prep 1 _ zeta0_norm
  by_cases h1 : l = 1
  · subst h1
    rw [ecGate_one]
    exact isProj_prep 2 _ zetaP_norm
  by_cases hc1 : l < 9
  · obtain ⟨t, rfl⟩ : ∃ t, l = 2 + t := ⟨l - 2, by omega⟩
    rw [ecGate_cx1 (by omega)]
    exact KFam.isProj_unitFam (cxOp_unitary (by decide) _)
  by_cases hc2 : l < 16
  · obtain ⟨t, rfl⟩ : ∃ t, l = 9 + t := ⟨l - 9, by omega⟩
    rw [ecGate_cx2 (by omega)]
    exact KFam.isProj_unitFam (cxOp_unitary (by decide) _)
  by_cases hc3 : l < 30
  · obtain ⟨t, rfl⟩ : ∃ t, l = 16 + t := ⟨l - 16, by omega⟩
    rw [ecGate_meas (by omega)]
    have e : (fun p : F2 × (Fin 7 → F2) => measOp t p.1 p.2) =
        fun p => zmeasOp t p.1 p.2 * (if t < 7 then hAt (sV t) else 1) :=
      funext fun p => measOp_eq p.1 p.2
    rw [e]
    by_cases ht : t < 7
    · simp only [ite_eq_left ht]
      exact isProj_mul_unitary (isProj_zmeas (by omega))
        (by rw [hAt_conjTranspose, hAt_mul_self]) (by rw [hAt_conjTranspose, hAt_mul_self])
    · simp only [ite_eq_right ht, Matrix.mul_one]
      exact isProj_zmeas (by omega)
  · obtain ⟨t, rfl⟩ : ∃ t, l = 30 + t := ⟨l - 30, by omega⟩
    rw [ecGate_corr (by omega)]
    exact KFam.isProj_unitFam (corrOp_unitary _)

theorem isProj_hOp (i : Fin 7) : (KFam.unitFam (hOp i)).IsProj :=
  KFam.isProj_unitFam (by
    rw [show hOp i = hAt (2, i) from rfl, hAt_conjTranspose, hAt_mul_self])

/-! ### Placing projective instruments on the register of the gadget -/

section Lift

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

theorem liftI_conjTranspose (ι : α → β) (M : Matrix (α → F2) (α → F2) ℂ) :
    (liftI ι M)ᴴ = liftI ι Mᴴ := by
  ext σ τ
  simp only [liftI, conjTranspose_apply, Matrix.of_apply]
  by_cases h : F2.EqOffRange ι τ σ
  · rw [ite_eq_left h, ite_eq_left (F2.eqOffRange_symm h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (F2.eqOffRange_symm h')), star_zero]

theorem liftI_zero (ι : α → β) : liftI ι (0 : Matrix (α → F2) (α → F2) ℂ) = 0 := by
  ext σ τ
  simp [liftI]

theorem eq_zero_of_liftI_eq_zero {ι : α → β} (hι : Function.Injective ι)
    {M : Matrix (α → F2) (α → F2) ℂ} (h : liftI ι M = 0) : M = 0 := by
  ext u v
  have h1 := congrFun (congrFun h (glueI ι u 0)) (glueI ι v 0)
  have hoff : F2.EqOffRange ι (glueI ι u 0) (glueI ι v 0) :=
    F2.eqOffRange_trans (offImg_glueI ι u 0) (F2.eqOffRange_symm (offImg_glueI ι v 0))
  simp only [liftI, Matrix.of_apply, ite_eq_left hoff, glueI_comp hι, Matrix.zero_apply] at h1
  exact h1

/-- **A projective instrument placed on the qubits `ι α` is a projective instrument.** -/
theorem isProj_liftK [DecidableEq α] {ι : α → β} (hι : Function.Injective ι) {G : KFam (α → F2)}
    (hG : G.IsProj) : (liftK ι G).IsProj where
  tp := by
    change ∑ k, (liftI ι (G.op k))ᴴ * liftI ι (G.op k) = 1
    simp only [liftI_conjTranspose, ← liftI_mul hι]
    rw [← liftI_sum]
    have htp : ∑ k, (G.op k)ᴴ * G.op k = 1 := hG.tp
    rw [htp, liftI_one]
  ne k h := hG.ne k (eq_zero_of_liftI_eq_zero hι h)
  orth a b hab := by
    change (liftI ι (G.op a))ᴴ * liftI ι (G.op a) * ((liftI ι (G.op b))ᴴ * liftI ι (G.op b)) = 0
    simp only [liftI_conjTranspose, ← liftI_mul hι]
    rw [hG.orth a b hab, liftI_zero]

end Lift

/-- **The `118` locations of the Steane EC gadget with verified ancillas are projective
instruments**: preparations of the blocks, `CNOT`s, `Z` measurements into dephased registers,
classically controlled Pauli corrections, Hadamard gates, `X` measurements. -/
theorem isProj_ftGate {l : ℕ} (hl : l < 118) : (ftGate l).IsProj := by
  by_cases h0 : l < 38
  · obtain ⟨t, rfl⟩ : ∃ t, l = 0 + t := ⟨l, by omega⟩
    rw [ftGate_ver0 (by omega)]
    exact isProj_liftK (ιV_injective 0) (isProj_vGate (by omega))
  by_cases h1 : l < 76
  · obtain ⟨t, rfl⟩ : ∃ t, l = 38 + t := ⟨l - 38, by omega⟩
    rw [ftGate_ver1 (by omega)]
    exact isProj_liftK (ιV_injective 1) (isProj_vGate (by omega))
  by_cases h2 : l < 83
  · obtain ⟨t, rfl⟩ : ∃ t, l = 76 + t := ⟨l - 76, by omega⟩
    rw [ftGate_had (by omega)]
    exact isProj_liftK Sum.inl_injective (isProj_hOp _)
  · obtain ⟨t, rfl⟩ : ∃ t, l = 83 + t := ⟨l - 83, by omega⟩
    rw [ftGate_ec (by omega)]
    exact isProj_liftK Sum.inl_injective (isProj_ecGate (by omega))

/-- **Trace preservation of the gadget**: a realization whose faulty locations are trace
preserving is trace preserving (its ideal locations are, as ideal locations of projective
instruments). -/
theorem FTReal.isTP_gad {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}
    (R : FTReal Eb F) (hF : ∀ l ∈ F, l < 118 → (R.f (R.a0 + l)).IsTP) : R.gad.IsTP := by
  have h : ∀ m ≤ 118, (KFam.chain R.f R.a0 m).IsTP := by
    intro m hm
    induction m with
    | zero => exact KFam.isTP_one
    | succ m ih =>
      rw [KFam.chain_succ]
      refine KFam.IsTP.comp ?_ (ih (by omega))
      by_cases hmF : m ∈ F
      · exact hF m hmF (by omega)
      · exact (R.loc_ideal m (by omega) hmF).isTP (isProj_ftGate (by omega)).tp
  exact h 118 le_rfl

end SteaneCh

end HilbertMB
