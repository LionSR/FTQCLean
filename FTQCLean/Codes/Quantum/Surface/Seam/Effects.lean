/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.Instrument

/-!
# Projectors and logical effects of the physical seam record

The branch keeps the individual eigenvalues of all seam rows on the
enlarged patch. The induced POVM on the two incoming patches resolves
joint logical ZZ, with the same weight for each compatible gauge record.
-/

open Finset Matrix QuantumCircuit

namespace LatticeSurgery.Seam

variable {m : ℕ}

/-- The squared modulus of the amplitude `2^{-m/2}` of `|+⟩^{⊗ m}`. -/
theorem plusAmp_norm (m : ℕ) : star (plusAmp ^ m) * plusAmp ^ m = ((2 : ℂ)⁻¹) ^ m := by
  simp only [plusAmp, map_pow, map_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_pow,
    ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

theorem zproj {Q : Type} [Fintype Q] [DecidableEq Q] (u : Q → F2) (s : F2) :
    Pauli.measProj (Pauli.ofZ u) s =
      diagonal (fun x => if u ⬝ᵥ x = s then (1 : ℂ) else 0) := by
  ext y x
  rcases F2.eq_zero_or_eq_one s with rfl|rfl <;>
    by_cases h : y = x <;>
    rcases F2.eq_zero_or_eq_one (u ⬝ᵥ x) with hz|hz <;>
    simp [Pauli.measProj,Pauli.toMatrix_neg,Pauli.toMatrix_apply,h,hz,
      Matrix.smul_apply] <;> norm_num [show (1 : F2).val = 1 by rfl]

def mask (m : ℕ) : Patches m → F2 := Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m)

theorem logical_ZZ (m : ℕ) :
    zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m) = Pauli.ofZ (mask m) := by
  change GenPauli.tensor (Pauli.ofZ (surfaceZLogRight m),Pauli.ofZ (surfaceZLogLeft m)) = _
  ext1
  · funext q
    cases q <;> rfl
  · rfl
  · rfl

/-- The product of the physical outcome signs is exactly the two-boundary
logical ZZ sign. Every bridge cancels, including at the two open ends. -/
theorem record_parity (y : Data m → F2) :
    ∑ r, syndrome y r = mask m ⬝ᵥ (y ∘ Sum.inl) := by
  change (∑ r : Row m, (surfaceMergeHZ m).row (.inr r) ⬝ᵥ y) = _
  rw [← sum_dotProduct,surfaceMerge_seam_prod_eq_ZZ]
  simp [dotProduct,Fintype.sum_sum_type,mask]

noncomputable def rowProjector (r : Row m) (b : F2) :=
  Pauli.measProj (Pauli.ofZ ((surfaceMergeHZ m).row (.inr r))) b

private theorem product_rows (rs : List (Row m)) (s : Row m → F2) :
    (rs.map (fun r => rowProjector r (s r))).prod =
      diagonal (fun y => if ∀ r ∈ rs, syndrome y r = s r then (1 : ℂ) else 0) := by
  classical
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.prod_cons,ih,rowProjector,zproj,diagonal_mul_diagonal]
    congr 1
    funext y
    change (if syndrome y r = s r then (1 : ℂ) else 0) * _ = _
    by_cases here : syndrome y r = s r <;>
      by_cases rest : ∀ i ∈ rs, syndrome y i = s i <;> simp [here,rest]

/-- Attach the actual fresh bridge plus states to the two incoming patches. -/
noncomputable def attach (m : ℕ) : Matrix (Data m → F2) (Patches m → F2) ℂ :=
  fun y x => if y ∘ Sum.inl = x then plusAmp ^ m else 0

/-- Attaching the bridge qubits in `|+⟩` is an isometry. -/
theorem attach_isometry (m : ℕ) : (attach m)ᴴ * attach m = 1 := by
  have amp : star (plusAmp ^ m) * plusAmp ^ m = ((2 : ℂ)⁻¹) ^ m := by
    simp only [plusAmp, map_pow, map_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_pow,
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  ext x x'
  rw [Matrix.mul_apply, ← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp,
    Fintype.sum_prod_type]
  have hs : ∀ (p : Patches m → F2) (b : Fin m → F2),
      (Equiv.sumArrowEquivProdArrow _ _ F2).symm (p, b) ∘ Sum.inl = p := fun _ _ => rfl
  rw [Finset.sum_eq_single x (fun p _ hp => Finset.sum_eq_zero fun b _ => by
    simp [attach, hs, hp]) (by simp)]
  simp only [attach, hs, conjTranspose_apply, ite_true]
  by_cases hx : x = x'
  · subst hx
    simp only [Matrix.one_apply_eq, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [amp, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  · simp [hx]

/-- Equality of Kraus operators on arbitrary patch inputs, before
normalization. In particular it applies on the pre-merge encoded space
and after tensoring with a spectator reference. -/
theorem branch_projectors (p : (round m).Index) :
    branch p = ((List.finRange (m + 1)).map (fun r => rowProjector r (record p r))).prod *
      attach m := by
  rw [product_rows]
  ext y x
  rw [diagonal_mul,branch_apply]
  have same : (∀ r ∈ List.finRange (m+1), syndrome y r = record p r) ↔ syndrome y = record p := by
    simp [funext_iff]
  simp only [same,attach]
  by_cases fit : syndrome y = record p <;> simp only [fit,ite_true,ite_false,true_and,false_and,
    one_mul,zero_mul]

private theorem syndrome_bridge (x : Patches m → F2) (g : Fin m → F2) :
    syndrome (Sum.elim x g) = syndrome (Sum.elim x 0) + g ᵥ* openRepCheck m := by
  funext r
  simp only [syndrome,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,
    Pi.zero_apply,mul_zero,sum_const_zero,add_zero,vecMul]
  congr 1
  apply sum_congr rfl
  intro i _
  change openRepCheck m i r * g i = g i * openRepCheck m i r
  exact mul_comm _ _

/-- For a fixed input word and a compatible record there is exactly one
bridge basis word. This uses the open repetition check, not periodic
boundary conditions. -/
theorem unique_bridge (x : Patches m → F2) (s : Row m → F2)
    (parity : ∑ r, s r = mask m ⬝ᵥ x) :
    ∃! g : Fin m → F2, syndrome (Sum.elim x g) = s := by
  let b := syndrome (Sum.elim x (0 : Fin m → F2))
  have hb : ∑ r, b r = mask m ⬝ᵥ x := record_parity _
  have even : ∑ r, (s - b) r = 0 := by simp only [Pi.sub_apply,sum_sub_distrib,parity,hb,sub_self]
  have mem : s-b ∈ LinearCode.ofGenerator (openRepCheck m) := by
    rw [← LinearCode.dual_ofCheck,ofCheck_openRepCheck_eq_span,LinearCode.mem_dual]
    intro a ha
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    calc
      _ = c * ∑ r, (s-b) r := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro r _
        simp
      _ = 0 := by rw [even,mul_zero]
  obtain ⟨g,hg⟩ := LinearCode.mem_ofGenerator.mp mem
  refine ⟨g,?_,?_⟩
  · change syndrome (Sum.elim x g) = s
    rw [syndrome_bridge,hg]
    change b + (s-b) = s
    abel
  · intro t ht
    change syndrome (Sum.elim x t) = s at ht
    rw [syndrome_bridge] at ht
    have htg : t ᵥ* openRepCheck m = g ᵥ* openRepCheck m := by
      rw [hg]
      change b + _ = s at ht
      exact eq_sub_of_add_eq' ht
    have hz : t - g ∈ LinearCode.ofCheck (openRepCheck m)ᵀ := by
      rw [LinearCode.mem_ofCheck,mulVec_transpose,sub_vecMul,htg,sub_self]
    rwa [ofCheck_openRepCheck_transpose_eq_bot,Submodule.mem_bot,sub_eq_zero] at hz

/-- The physical effect for one detailed outcome equals a constant times
the exact two-block logical parity projector. The quantum output still
resolves the individual seam eigenvalues, as in `branch_projectors`. -/
theorem branch_effect (p : (round m).Index) :
    (branch p)ᴴ * branch p = ((2 : ℂ)⁻¹ ^ m) •
      Pauli.measProj (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m))
        (∑ r, record p r) := by
  classical
  rw [logical_ZZ,zproj]
  ext x' x
  rw [Matrix.mul_apply,Matrix.smul_apply]
  simp only [Matrix.conjTranspose_apply,smul_eq_mul]
  by_cases same : x' = x
  · subst x'
    rw [diagonal_apply_eq]
    by_cases h : mask m ⬝ᵥ x = ∑ r, record p r
    · rw [ite_eq_left h,mul_one]
      obtain ⟨g,hg,uniq⟩ := unique_bridge x (record p) h.symm
      let y := Sum.elim x g
      have val : branch p y x = plusAmp ^ m := (branch_apply ..).trans (ite_eq_left ⟨hg,rfl⟩)
      rw [sum_eq_single y,val]
      · exact plusAmp_norm m
      · intro z _ ne
        have bad : ¬(syndrome z = record p ∧ z ∘ Sum.inl = x) := by
          rintro ⟨fit,patch⟩
          have pack : Sum.elim x (z ∘ Sum.inr) = z := by
            funext q
            cases q with
            | inl q => exact (congrFun patch q).symm
            | inr i => rfl
          have e := uniq (z ∘ Sum.inr) ((congrArg syndrome pack).trans fit)
          exact ne (pack.symm.trans (congrArg (Sum.elim x) e))
        rw [branch_apply,ite_eq_right bad,mul_zero]
      · simp
    · rw [ite_eq_right h,mul_zero]
      apply sum_eq_zero
      intro y _
      have bad : ¬(syndrome y = record p ∧ y ∘ Sum.inl = x) := by
        rintro ⟨fit,patch⟩
        exact h (by rw [← patch,← record_parity,fit])
      rw [branch_apply,ite_eq_right bad,mul_zero]
  · rw [diagonal_apply_ne _ same,mul_zero]
    apply sum_eq_zero
    intro y _
    rw [branch_apply,branch_apply]
    split_ifs <;> simp_all

/-- A detailed outcome on an arbitrary patch/reference input. The
unnormalized reference Gram matrix retains all cross-column terms;
its trace gives the corresponding branch probability on normalized input. -/
theorem reference_gram {R : Type} (p : (round m).Index) (Ψ : Matrix (Patches m → F2) R ℂ) :
    (branch p * Ψ)ᴴ * (branch p * Ψ) = ((2 : ℂ)⁻¹ ^ m) •
      (Ψᴴ * Pauli.measProj (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m))
        (∑ r, record p r) * Ψ) := by
  calc
    _ = Ψᴴ * ((branch p)ᴴ * branch p) * Ψ := by simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [branch_effect,Matrix.mul_smul,Matrix.smul_mul]

/-- The first m seam bits can be chosen arbitrarily at fixed parity; the
last bit is then forced. This also covers m = 0. -/
def gaugeEquiv (m : ℕ) (b : F2) : (Fin m → F2) ≃ {s : Row m → F2 // ∑ r, s r = b} where
  toFun g := ⟨Fin.lastCases (b - ∑ i, g i) g, by
    rw [Fin.sum_univ_castSucc]
    simp⟩
  invFun s := s.val ∘ Fin.castSucc
  left_inv g := by
    funext i
    exact Fin.lastCases_castSucc (motive := fun _ => F2) (i := i)
  right_inv s := by
    apply Subtype.ext
    funext r
    change Fin.lastCases (motive := fun _ => F2) (b - ∑ i : Fin m, s.val i.castSucc)
      (fun i => s.val i.castSucc) r = s.val r
    refine Fin.lastCases ?_ (fun i => ?_) r
    · rw [Fin.lastCases_last]
      have h := s.property
      rw [Fin.sum_univ_castSucc] at h
      exact sub_eq_of_eq_add (h.symm.trans (add_comm ..))
    · simp

/-- Coarse graining the actual physical branches by XOR of their read
bits realizes the ideal logical ZZ POVM on the incoming patches. -/
theorem parity_effect (b : F2) :
    (∑ p : (round m).Index with ∑ r, record p r = b, (branch p)ᴴ * branch p) =
      Pauli.measProj (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m)) b := by
  classical
  let P := Pauli.measProj (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m)) b
  let e := (recordEquiv m).subtypeEquiv (p := fun p => ∑ r, record p r = b)
    (q := fun s => ∑ r, s r = b) (fun _ => Iff.rfl)
  have count : (univ.filter (fun p : (round m).Index => ∑ r, record p r = b)).card = 2^m := by
    rw [← Fintype.card_subtype,Fintype.card_congr e,← Fintype.card_congr (gaugeEquiv m b)]
    simp [F2]
  calc
    _ = ∑ _p ∈ univ.filter (fun p : (round m).Index => ∑ r, record p r = b),
        ((2 : ℂ)⁻¹ ^ m) • P := sum_congr rfl fun p hp => by rw [branch_effect,(mem_filter.mp hp).2]
    _ = _ := by
      rw [sum_const,count,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
      simp [P]

end LatticeSurgery.Seam
