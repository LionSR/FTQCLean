/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.CodeSwitching
import FTQCLean.Codes.Quantum.Distillation.Hilbert
import FTQCLean.Codes.Quantum.Small.Repetition
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit
import FTQCLean.FT.Surface.LatticeSurgery.XXFaults
import FTQCLean.Stabilizer.CSSLogicalBasis

/-!
# The outcomes of a rough merge and the pairing of its defects

In the rough merge of two planar patches the `m + 1` new vertex operators on the seam are measured
on two code states and `m` seam qubits in `|0⟩`. This file proves three statements about the
outcomes `t` and the corrected state.

## Main statements

* `LatticeSurgery.roughMergeProb_eq`: the probability of the outcomes `t` is `2^{-m}` times the
  probability of the outcome `∑_c t_c` of a measurement of `X̄_top X̄_bot`. So given the parity,
  which is the outcome of the logical measurement, the outcomes are uniformly distributed, and all
  outcomes `+1` occur with probability at most `2^{-m}`.
* `LatticeSurgery.sum_roughMergeProb_eq`: the outcomes at any set `A` of vertices other than all of
  them are independent and uniformly random: every value of them has probability `2^{-|A|}`.
* `LatticeSurgery.corrected_mem_codeSpace`: if the parity is even, `Z^e` with any chain `e` whose
  end points are the defects returns the state to the code space of the merged patch. Such a chain
  exists on the seam (`LatticeSurgery.exists_seam_pairing`).
* `LatticeSurgery.pairing_unique`: two chains `e`, `e'` with the same end points that use no edge at
  a rough boundary give the same state, since `e + e'` is a sum of faces
  (`LatticeSurgery.mem_C_Z_of_closed`). Two chains that differ in the parity of their crossings with
  the rough boundary give states that differ by the logical `Z̄` of the merged patch
  (`LatticeSurgery.pairing_differs_by_logical`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 17.3.3, lattice merging.
-/

open Finset Matrix

namespace LatticeSurgery

open CSSCode

variable (m : ℕ)

/-! ### Outcome probabilities -/

/-- The norm of a state of the merged patch, split by the values of the seam qubits. -/
theorem star_dotProduct_eq_sum_seamProj (v : (RoughQubit m → F2) → ℂ) :
    star v ⬝ᵥ v =
      ∑ s, star (seamProj (seam m) s *ᵥ v) ⬝ᵥ (seamProj (seam m) s *ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, seamProj_mulVec_apply]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (y ∘ seam m)]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

/-- Gluing a patch state to basis states of the seam qubits preserves the norm. -/
theorem star_seamGlue_dotProduct (Ψ : (SurfaceQubit m ⊕ SurfaceQubit m → F2) → ℂ)
    (s : Fin m → F2) : star (seamGlue m Ψ s) ⬝ᵥ seamGlue m Ψ s = star Ψ ⬝ᵥ Ψ := by
  have h1 : star (seamGlue m Ψ s) ⬝ᵥ seamGlue m Ψ s = ∑ y with y ∘ seam m = s,
      star (Ψ (Sum.elim (y ∘ embTop m) (y ∘ embBot m))) *
        Ψ (Sum.elim (y ∘ embTop m) (y ∘ embBot m)) := by
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    simp only [Pi.star_apply, seamGlue]
    split_ifs <;> simp
  rw [h1]
  refine sum_nbij' (fun y => Sum.elim (y ∘ embTop m) (y ∘ embBot m))
    (fun w => glue m (w ∘ Sum.inl) (w ∘ Sum.inr) s) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact mem_univ _
  · intro w _
    exact mem_filter.2 ⟨mem_univ _, comp_seam_glue m _ _ _⟩
  · intro y hy
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, ← (mem_filter.1 hy).2, glue_parts]
  · intro w _
    rw [comp_embTop_glue, comp_embBot_glue, Sum.elim_comp_inl_inr]
  · intro y _; rfl

/-- The Born weight of the outcomes `t` of the new vertex operators in a rough merge of the patch
states `ψ₁` and `ψ₂` with the seam qubits in `|0⟩`. For normalized `ψ₁`, `ψ₂` it is the probability
of `t`. -/
noncomputable def roughMergeProb (ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ) (t : Fin (m + 1) → F2) : ℂ :=
  star (AncillaMeas.synProj (fun c => Pauli.ofX (seamCheck m c)) t *ᵥ
      seamGlue m (tensorSum ψ₁ ψ₂) 0) ⬝ᵥ
    (AncillaMeas.synProj (fun c => Pauli.ofX (seamCheck m c)) t *ᵥ
      seamGlue m (tensorSum ψ₁ ψ₂) 0)

/-- **The outcome probabilities of a rough merge.** The outcomes `t` of the `m + 1` new vertex
operators have probability `2^{-m}` times the probability of the outcome `∑_c t_c` of a measurement
of `X̄_top X̄_bot`. -/
theorem roughMergeProb_eq (t : Fin (m + 1) → F2) {ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ}
    (h₁ : ψ₁ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h₂ : ψ₂ ∈ (surfaceCode m).toStabCode.codeSpace) :
    roughMergeProb m ψ₁ ψ₂ t = (1 / 2 : ℂ) ^ m *
      (star (Pauli.measProj (xxOp (topBlock m) (surfaceLogicalBlock m)) (∑ c, t c) *ᵥ
          tensorSum ψ₁ ψ₂) ⬝ᵥ
        (Pauli.measProj (xxOp (topBlock m) (surfaceLogicalBlock m)) (∑ c, t c) *ᵥ
          tensorSum ψ₁ ψ₂)) := by
  rw [roughMergeProb, star_dotProduct_eq_sum_seamProj]
  set Φ := Pauli.measProj (xxOp (topBlock m) (surfaceLogicalBlock m)) (∑ c, t c) *ᵥ
    tensorSum ψ₁ ψ₂ with hΦ
  have hs : ∀ s : Fin m → F2,
      star (seamProj (seam m) s *ᵥ (AncillaMeas.synProj (fun c => Pauli.ofX (seamCheck m c)) t *ᵥ
          seamGlue m (tensorSum ψ₁ ψ₂) 0)) ⬝ᵥ
        (seamProj (seam m) s *ᵥ (AncillaMeas.synProj (fun c => Pauli.ofX (seamCheck m c)) t *ᵥ
          seamGlue m (tensorSum ψ₁ ψ₂) 0)) = (1 / 4 : ℂ) ^ m * (star Φ ⬝ᵥ Φ) := by
    intro s
    rw [roughMergeSplit m t s h₁ h₂, ← hΦ, star_smul, smul_dotProduct, dotProduct_smul,
      star_seamGlue_dotProduct, star_mulVec_dotProduct_mulVec, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup _), one_mulVec, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
    congr 1
    have hsign : star ((-1 : ℂ) ^ (∑ c, seamPrefix m s c * t c).val) *
        (-1 : ℂ) ^ (∑ c, seamPrefix m s c * t c).val = 1 := by
      rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h4 : star ((1 / 2 : ℂ) ^ m) * (1 / 2 : ℂ) ^ m = (1 / 4 : ℂ) ^ m := by
      rw [star_pow, ← mul_pow]
      norm_num
    rw [star_mul', mul_mul_mul_comm, h4, hsign, mul_one]
  rw [sum_congr rfl fun s _ => hs s, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card F2 = 2 from ZMod.card 2, nsmul_eq_mul, ← mul_assoc]
  congr 1
  push_cast
  rw [← mul_pow]
  norm_num

/-- Flipping the outcome at one vertex exchanges the two outcomes of the logical measurement, so the
probabilities of `t` and of its flip add up to `2^{-m}` on normalized states. -/
theorem roughMergeProb_add_flip (t : Fin (m + 1) → F2) (c₀ : Fin (m + 1))
    {ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ} (h₁ : ψ₁ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h₂ : ψ₂ ∈ (surfaceCode m).toStabCode.codeSpace) :
    roughMergeProb m ψ₁ ψ₂ t + roughMergeProb m ψ₁ ψ₂ (t + Pi.single c₀ 1) =
      (1 / 2 : ℂ) ^ m * ((star ψ₁ ⬝ᵥ ψ₁) * (star ψ₂ ⬝ᵥ ψ₂)) := by
  have hsum : ∑ c, (t + Pi.single c₀ 1 : Fin (m + 1) → F2) c = ∑ c, t c + 1 := by
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
  have hH := xxOp_isHermitian (topBlock m) (surfaceLogicalBlock m)
  rw [roughMergeProb_eq m t h₁ h₂, roughMergeProb_eq m _ h₁ h₂, hsum, ← mul_add,
    ← star_tensorSum_dotProduct]
  congr 1
  simp only [star_mulVec_dotProduct_mulVec, AncillaMeas.conjTranspose_measProj_mul_self hH]
  rw [← dotProduct_add, ← add_mulVec]
  suffices h : ∀ b : F2, Pauli.measProj (xxOp (topBlock m) (surfaceLogicalBlock m)) b +
      Pauli.measProj (xxOp (topBlock m) (surfaceLogicalBlock m)) (b + 1) = 1 by
    rw [h, one_mulVec]
  intro b
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [zero_add, Pauli.measProj_zero_add_measProj_one]
  · rw [show (1 : F2) + 1 = 0 from rfl, add_comm, Pauli.measProj_zero_add_measProj_one]

/-- **The outcomes at all but one vertex are independent and uniformly random.** For any set `A` of
new vertices other than the set of all of them, and any prescribed values `u` on `A`, the outcomes
agree with `u` on `A` with probability `2^{-|A|}`. -/
theorem sum_roughMergeProb_eq {A : Finset (Fin (m + 1))} (hA : A ≠ univ) (u : Fin (m + 1) → F2)
    {ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ} (h₁ : ψ₁ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h₂ : ψ₂ ∈ (surfaceCode m).toStabCode.codeSpace) (hn₁ : star ψ₁ ⬝ᵥ ψ₁ = 1)
    (hn₂ : star ψ₂ ⬝ᵥ ψ₂ = 1) :
    ∑ t with ∀ c ∈ A, t c = u c, roughMergeProb m ψ₁ ψ₂ t = (1 / 2 : ℂ) ^ #A := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ ∉ A := by
    by_contra h
    push Not at h
    exact hA (eq_univ_iff_forall.2 h)
  set S : Finset (Fin (m + 1) → F2) := {t | ∀ c ∈ A, t c = u c} with hS
  have hflip : ∑ t ∈ S, roughMergeProb m ψ₁ ψ₂ (t + Pi.single c₀ 1) =
      ∑ t ∈ S, roughMergeProb m ψ₁ ψ₂ t := by
    have hmem : ∀ t ∈ S, t + Pi.single c₀ 1 ∈ S := fun t ht => by
      refine mem_filter.2 ⟨mem_univ _, fun c hc => ?_⟩
      rw [Pi.add_apply, Pi.single_eq_of_ne (show c ≠ c₀ from fun h => hc₀ (h ▸ hc)), add_zero]
      exact (mem_filter.1 ht).2 c hc
    have hinv : ∀ t : Fin (m + 1) → F2, t + Pi.single c₀ 1 + Pi.single c₀ 1 = t := fun t => by
      rw [add_assoc, F2.vec_add_self, add_zero]
    exact sum_nbij' (· + Pi.single c₀ 1) (· + Pi.single c₀ 1) hmem hmem (fun t _ => hinv t)
      (fun t _ => hinv t) fun t _ => rfl
  have hcard : #S * 2 ^ #A = 2 ^ (m + 1) := by
    have h1 : S = Fintype.piFinset fun c => if c ∈ A then {u c} else univ := by
      ext t
      rw [hS, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun h c => ?_, fun h => ⟨mem_univ _, fun c hc => ?_⟩⟩
      · split_ifs with hc
        · exact mem_singleton.2 (h.2 c hc)
        · exact mem_univ _
      · have h2 := h c
        rw [ite_eq_left hc] at h2
        exact mem_singleton.1 h2
    have h2 : ∀ c, #(if c ∈ A then {u c} else univ : Finset F2) * (if c ∈ A then 2 else 1) = 2 := by
      intro c
      split_ifs
      · rw [card_singleton, one_mul]
      · rw [mul_one, card_univ]; exact ZMod.card 2
    have h3 : 2 ^ #A = ∏ c : Fin (m + 1), if c ∈ A then 2 else 1 := by
      rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
    rw [h1, Fintype.card_piFinset, h3, ← prod_mul_distrib, prod_congr rfl fun c _ => h2 c,
      prod_const, card_univ, Fintype.card_fin]
  have hsum : 2 * ∑ t ∈ S, roughMergeProb m ψ₁ ψ₂ t = #S * (1 / 2 : ℂ) ^ m := by
    rw [two_mul]
    nth_rewrite 2 [← hflip]
    rw [← sum_add_distrib, sum_congr rfl fun t _ => roughMergeProb_add_flip m t c₀ h₁ h₂, hn₁, hn₂,
      mul_one, mul_one, sum_const, nsmul_eq_mul]
  have hcard' : (#S : ℂ) * 2 ^ #A = 2 ^ (m + 1) := by exact_mod_cast hcard
  have h2 : (2 : ℂ) ^ #A ≠ 0 := by positivity
  have h2m : (2 : ℂ) ^ m ≠ 0 := by positivity
  have hS' : (#S : ℂ) = 2 ^ (m + 1) / 2 ^ #A := by rw [eq_div_iff h2, hcard']
  rw [hS', one_div, inv_pow] at hsum
  rw [one_div, inv_pow]
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) (hsum.trans ?_)
  rw [pow_succ]
  field_simp

/-! ### Chains on the merged patch -/

/-- The logical basis of the merged patch: `X̄` along the upper rough boundary and `Z̄` along the
first column. -/
theorem roughMerge_isLogicalBasis :
    (roughMergeCode m).IsLogicalBasis (fun _ : Unit => Rect.xRow (2 * m + 1) m 0)
      (fun _ => Rect.zCol (2 * m + 1) m 0) :=
  ⟨fun _ => Rect.xRow_mem_dual _ _ _, fun _ => Rect.zCol_mem_dual _ _ _,
    fun _ => Rect.xRow_dotProduct_zCol _ _ _ _, fun k k' h => absurd (Subsingleton.elim k k') h,
    by rw [roughMerge_numLogical, Fintype.card_unit]⟩

/-- A chain commutes with the `X` stabilizers iff its boundary vanishes. -/
theorem mem_C_X_dual_iff {e : RoughQubit m → F2} :
    e ∈ (roughMergeCode m).C_X.dual ↔ roughHX m *ᵥ e = 0 := by
  rw [roughMergeCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  rfl

/-- The overlap of a chain with `X̄` along the upper rough boundary counts its edges there. -/
theorem xRow_zero_dotProduct (e : RoughQubit m → F2) :
    Rect.xRow (2 * m + 1) m 0 ⬝ᵥ e = ∑ c, e (.inl (0, c)) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Rect.xRow, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, ite_mul, one_mul]
  rw [sum_eq_single 0]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

variable {m}

/-- **A closed chain that meets the upper rough boundary an even number of times is trivial**: it is
a sum of faces of the merged patch. -/
theorem mem_C_Z_of_closed {e : RoughQubit m → F2} (he : roughHX m *ᵥ e = 0)
    (h : ∑ c, e (.inl (0, c)) = 0) : e ∈ (roughMergeCode m).C_Z :=
  (roughMerge_isLogicalBasis m).mem_C_Z_of_forall ((mem_C_X_dual_iff m).2 he) fun _ => by
    rw [xRow_zero_dotProduct, h]

/-- `Z^{e'}` is `Z^e` followed by `Z^{e + e'}`. -/
private theorem ofZ_mulVec_eq (e e' : RoughQubit m → F2) (φ : (RoughQubit m → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ e') *ᵥ φ =
      Pauli.toMatrix (Pauli.ofZ (e + e')) *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ φ) := by
  rw [mulVec_mulVec, ← map_mul, ← GenPauli.ofZ_add, add_right_comm, F2.vec_add_self, zero_add]

/-- **Different pairings of the defects give the same state.** Let `e` and `e'` be chains with the
same end points, and let `Z^e` return `φ` to the code space of the merged patch. If `e` and `e'`
meet the upper rough boundary the same number of times modulo two, in particular if they use no edge
there, then `Z^{e'}` gives the same code state. -/
theorem pairing_unique {φ : (RoughQubit m → F2) → ℂ} {e e' : RoughQubit m → F2}
    (hd : roughHX m *ᵥ e = roughHX m *ᵥ e')
    (h : ∑ c, e (.inl (0, c)) = ∑ c, e' (.inl (0, c)))
    (hφ : Pauli.toMatrix (Pauli.ofZ e) *ᵥ φ ∈ (roughMergeCode m).toStabCode.codeSpace) :
    Pauli.toMatrix (Pauli.ofZ e') *ᵥ φ = Pauli.toMatrix (Pauli.ofZ e) *ᵥ φ := by
  rw [ofZ_mulVec_eq e e']
  refine (mem_codeSpace_iff_le.1 hφ).2 (mem_C_Z_of_closed ?_ ?_)
  · change roughHX m *ᵥ (e + e') = 0
    rw [mulVec_add, hd, F2.vec_add_self]
  · change ∑ c, (e (.inl (0, c)) + e' (.inl (0, c))) = 0
    rw [sum_add_distrib, h, F2.add_self]

/-- Two chains with the same end points that meet the upper rough boundary a different number of
times modulo two give code states that differ by the logical `Z̄` of the merged patch. -/
theorem pairing_differs_by_logical {φ : (RoughQubit m → F2) → ℂ} {e e' : RoughQubit m → F2}
    (hd : roughHX m *ᵥ e = roughHX m *ᵥ e')
    (h : ∑ c, e (.inl (0, c)) = ∑ c, e' (.inl (0, c)) + 1)
    (hφ : Pauli.toMatrix (Pauli.ofZ e) *ᵥ φ ∈ (roughMergeCode m).toStabCode.codeSpace) :
    Pauli.toMatrix (Pauli.ofZ e') *ᵥ φ =
      Pauli.toMatrix (Pauli.ofZ (Rect.zCol (2 * m + 1) m 0)) *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ φ) := by
  have hz : roughHX m *ᵥ Rect.zCol (2 * m + 1) m 0 = 0 :=
    (mem_C_X_dual_iff m).1 (Rect.zCol_mem_dual _ _ _)
  have hz1 : ∑ c, Rect.zCol (2 * m + 1) m 0 (.inl (0, c)) = 1 := by
    rw [← xRow_zero_dotProduct, Rect.xRow_dotProduct_zCol]
  have key := pairing_unique (e' := e' + Rect.zCol (2 * m + 1) m 0) (by rw [mulVec_add, hz, hd,
    add_zero]) (by simp only [Pi.add_apply, sum_add_distrib]; rw [hz1, h]) hφ
  rw [← key, mulVec_mulVec, ← map_mul, ← GenPauli.ofZ_add, add_left_comm, F2.vec_add_self, add_zero]

/-! ### The state after the merge -/

section Syn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (h : Fin r → ι → F2) (t : Fin r → F2)
  {ψ : (ι → F2) → ℂ}

/-- An `X`-type operator that fixes a state fixes its projections onto the outcomes of `X`-type
measurements. -/
theorem ofX_mulVec_synProj {v : ι → F2} (hv : Pauli.toMatrix (Pauli.ofX v) *ᵥ ψ = ψ) :
    Pauli.toMatrix (Pauli.ofX v) *ᵥ (AncillaMeas.synProj (fun j => Pauli.ofX (h j)) t *ᵥ ψ) =
      AncillaMeas.synProj (fun j => Pauli.ofX (h j)) t *ᵥ ψ := by
  funext y
  rw [Pauli.toMatrix_ofX_mulVec_apply, synProj_ofX_mulVec_apply, synProj_ofX_mulVec_apply]
  congr 1
  refine sum_congr rfl fun κ _ => ?_
  congr 1
  rw [add_right_comm]
  exact (Pauli.toMatrix_ofX_mulVec_apply v ψ _).symm.trans (congrFun hv _)

/-- After the measurement of `X`-type operators with outcomes `t` the state is an eigenstate of each
of them with eigenvalue `(-1)^{t_c}`. -/
theorem ofX_mulVec_synProj_self (c : Fin r) :
    Pauli.toMatrix (Pauli.ofX (h c)) *ᵥ (AncillaMeas.synProj (fun j => Pauli.ofX (h j)) t *ᵥ ψ) =
      (-1 : ℂ) ^ (t c).val • (AncillaMeas.synProj (fun j => Pauli.ofX (h j)) t *ᵥ ψ) := by
  funext y
  rw [Pauli.toMatrix_ofX_mulVec_apply, Pi.smul_apply, synProj_ofX_mulVec_apply,
    synProj_ofX_mulVec_apply, smul_eq_mul, mul_left_comm]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single c 1 : Fin r → F2)), mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  have h1 : ∑ j, (κ + Pi.single c 1 : Fin r → F2) j * t j = t c + ∑ j, κ j * t j := by
    simp only [Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
    rw [add_comm]
  have h2 : y + h c + ∑ j, (κ + Pi.single c 1 : Fin r → F2) j • h j = y + ∑ j, κ j • h j := by
    simp only [Pi.add_apply, add_smul, sum_add_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, sum_ite_eq', mem_univ, ite_true]
    rw [add_assoc, add_left_comm (h c), F2.vec_add_self, add_zero]
  rw [Equiv.coe_addRight, h1, h2, F2.neg_one_pow_val_add, mul_assoc]

/-- A `Z`-type operator that commutes with the measured `X`-type operators and fixes a state fixes
its projections onto the outcomes. -/
theorem ofZ_mulVec_synProj {z : ι → F2} (hz : ∀ j, z ⬝ᵥ h j = 0)
    (hv : Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ = ψ) :
    Pauli.toMatrix (Pauli.ofZ z) *ᵥ (AncillaMeas.synProj (fun j => Pauli.ofX (h j)) t *ᵥ ψ) =
      AncillaMeas.synProj (fun j => Pauli.ofX (h j)) t *ᵥ ψ := by
  funext y
  rw [Pauli.toMatrix_ofZ_mulVec_apply, synProj_ofX_mulVec_apply, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun κ _ => ?_
  rw [mul_left_comm]
  congr 1
  have h0 : z ⬝ᵥ ∑ j, κ j • h j = 0 := by
    rw [dotProduct_sum]
    exact sum_eq_zero fun j _ => by rw [dotProduct_smul, hz, smul_zero]
  have h1 := congrFun hv (y + ∑ j, κ j • h j)
  rwa [Pauli.toMatrix_ofZ_mulVec_apply, dotProduct_add, h0, add_zero] at h1

end Syn

/-- A vertex operator of the merged patch off the seam is a vertex operator of the top patch or of
the bottom patch. -/
theorem roughHX_row_eq_glue {i : Fin (2 * m + 1)} (hi : i.val ≠ m) (c : Fin (m + 1)) :
    ∃ u₁ ∈ (surfaceCode m).C_X, ∃ u₂ ∈ (surfaceCode m).C_X,
      (roughHX m).row (i, c) = glue m u₁ u₂ 0 := by
  have hrow : ∀ p, (hgpHX (openRepCheck m) (openRepCheck m)).row p ∈ (surfaceCode m).C_X :=
    fun p => LinearCode.row_mem_ofGenerator _ p
  have hi' := i.isLt
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · refine ⟨_, hrow (⟨i.val, h⟩, c), 0, zero_mem _, ?_⟩
    funext q
    rcases q with ⟨r, c'⟩ | ⟨i', j⟩
    · simp only [Matrix.row_apply, roughHX, hgpHX_apply_inl, glue, openRepCheck, Matrix.of_apply,
        Pi.zero_apply]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp only [Matrix.row_apply, roughHX, hgpHX_apply_inr, glue, Pi.zero_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; omega)
  · refine ⟨0, zero_mem _, _, hrow (⟨i.val - (m + 1), by omega⟩, c), ?_⟩
    funext q
    rcases q with ⟨r, c'⟩ | ⟨i', j⟩
    · simp only [Matrix.row_apply, roughHX, hgpHX_apply_inl, glue, openRepCheck, Matrix.of_apply,
        Pi.zero_apply]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp only [Matrix.row_apply, roughHX, hgpHX_apply_inr, glue, Pi.zero_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; omega)

/-- Before the merge, `X`-type stabilizers of the two patches fix the state. -/
theorem ofX_glue_mulVec_seamGlue {u₁ u₂ : SurfaceQubit m → F2} (hu₁ : u₁ ∈ (surfaceCode m).C_X)
    (hu₂ : u₂ ∈ (surfaceCode m).C_X) {ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ}
    (h₁ : ψ₁ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h₂ : ψ₂ ∈ (surfaceCode m).toStabCode.codeSpace) :
    Pauli.toMatrix (Pauli.ofX (glue m u₁ u₂ 0)) *ᵥ seamGlue m (tensorSum ψ₁ ψ₂) 0 =
      seamGlue m (tensorSum ψ₁ ψ₂) 0 := by
  have e₁ := (mem_codeSpace_iff_le.1 h₁).1 hu₁
  have e₂ := (mem_codeSpace_iff_le.1 h₂).1 hu₂
  funext y
  have hy : y + glue m u₁ u₂ 0 =
      glue m (y ∘ embTop m + u₁) (y ∘ embBot m + u₂) (y ∘ seam m) := by
    conv_lhs => rw [← glue_parts m y]
    rw [← glue_add, add_zero]
  rw [Pauli.toMatrix_ofX_mulVec_apply, hy, seamGlue_glue, seamGlue]
  split_ifs with h
  · simp only [tensorSum, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [← Pauli.toMatrix_ofX_mulVec_apply u₁ ψ₁, ← Pauli.toMatrix_ofX_mulVec_apply u₂ ψ₂,
      mem_fixX.1 e₁, mem_fixX.1 e₂]
  · rfl

/-- Before the merge, a `Z`-type operator that is a stabilizer on each patch fixes the state. -/
theorem ofZ_glue_mulVec_seamGlue {z₁ z₂ : SurfaceQubit m → F2} (hz₁ : z₁ ∈ (surfaceCode m).C_Z)
    (hz₂ : z₂ ∈ (surfaceCode m).C_Z) (s : Fin m → F2) {ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ}
    (h₁ : ψ₁ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h₂ : ψ₂ ∈ (surfaceCode m).toStabCode.codeSpace) :
    Pauli.toMatrix (Pauli.ofZ (glue m z₁ z₂ s)) *ᵥ seamGlue m (tensorSum ψ₁ ψ₂) 0 =
      seamGlue m (tensorSum ψ₁ ψ₂) 0 := by
  have e₁ := (mem_codeSpace_iff_le.1 h₁).2 hz₁
  have e₂ := (mem_codeSpace_iff_le.1 h₂).2 hz₂
  funext y
  rw [Pauli.toMatrix_ofZ_mulVec_apply, seamGlue]
  split_ifs with h
  · have hd : glue m z₁ z₂ s ⬝ᵥ y = z₁ ⬝ᵥ (y ∘ embTop m) + z₂ ⬝ᵥ (y ∘ embBot m) := by
      have h3 : RoughSeam.seamPart m y = 0 := h
      have h4 : RoughSeam.top m y = y ∘ embTop m := by
        funext q; rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> rfl
      have h5 : RoughSeam.bot m y = y ∘ embBot m := by
        funext q; rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> rfl
      rw [RoughSeam.glue_dotProduct, h3, dotProduct_zero, add_zero, h4, h5]
    have e₁' := congrFun (mem_fixZ.1 e₁) (y ∘ embTop m)
    have e₂' := congrFun (mem_fixZ.1 e₂) (y ∘ embBot m)
    rw [Pauli.toMatrix_ofZ_mulVec_apply] at e₁' e₂'
    simp only [tensorSum, Sum.elim_comp_inl, Sum.elim_comp_inr]
    conv_rhs => rw [← e₁', ← e₂']
    rw [hd, F2.neg_one_pow_val_add]
    ring
  · rw [mul_zero]

/-- **Correcting the defects of a merge.** Let the merge of two patch code states give the outcomes
`t`, with defects at the vertices of the seam with `t_c = 1`. If `e` is a chain whose end points are
the defects, `Z^e` returns the state to the code space of the merged patch. -/
theorem corrected_mem_codeSpace (t : Fin (m + 1) → F2) {e : RoughQubit m → F2}
    (he : roughHX m *ᵥ e = fun p => if p.1.val = m then t p.2 else 0)
    {ψ₁ ψ₂ : (SurfaceQubit m → F2) → ℂ} (h₁ : ψ₁ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h₂ : ψ₂ ∈ (surfaceCode m).toStabCode.codeSpace) :
    Pauli.toMatrix (Pauli.ofZ e) *ᵥ
        (AncillaMeas.synProj (fun c => Pauli.ofX (seamCheck m c)) t *ᵥ
          seamGlue m (tensorSum ψ₁ ψ₂) 0) ∈ (roughMergeCode m).toStabCode.codeSpace := by
  set φ := AncillaMeas.synProj (fun c => Pauli.ofX (seamCheck m c)) t *ᵥ
    seamGlue m (tensorSum ψ₁ ψ₂) 0 with hφ
  have hX : (roughMergeCode m).C_X = Submodule.span F2 (Set.range (roughHX m).row) := rfl
  have hZ : (roughMergeCode m).C_Z = Submodule.span F2
      (Set.range (hgpHZ (openRepCheck (2 * m + 1)) (openRepCheck m)).row) := rfl
  refine mem_codeSpace_iff_le.2 ⟨?_, ?_⟩
  · rw [hX, Submodule.span_le]
    rintro _ ⟨⟨i, c⟩, rfl⟩
    refine mem_fixX.2 ?_
    have hsyn : (roughHX m).row (i, c) ⬝ᵥ e = if i.val = m then t c else 0 := congrFun he (i, c)
    have hv : Pauli.toMatrix (Pauli.ofX ((roughHX m).row (i, c))) *ᵥ φ =
        (-1 : ℂ) ^ (if i.val = m then t c else 0 : F2).val • φ := by
      split_ifs with hi
      · have hi' : i = ⟨m, by omega⟩ := Fin.ext hi
        rw [hi']
        exact ofX_mulVec_synProj_self (seamCheck m) t c
      · obtain ⟨u₁, hu₁, u₂, hu₂, hr⟩ := roughHX_row_eq_glue hi c
        rw [hr, ZMod.val_zero, pow_zero, one_smul]
        exact ofX_mulVec_synProj _ _ (ofX_glue_mulVec_seamGlue hu₁ hu₂ h₁ h₂)
    funext y
    have hvy := congrFun hv y
    rw [Pauli.toMatrix_ofX_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hvy
    rw [Pauli.toMatrix_ofX_mulVec_apply, Pauli.toMatrix_ofZ_mulVec_apply,
      Pauli.toMatrix_ofZ_mulVec_apply, hvy, dotProduct_add, dotProduct_comm e ((roughHX m).row _),
      hsyn, F2.neg_one_pow_val_add, mul_assoc, ← mul_assoc ((-1 : ℂ) ^ _) ((-1 : ℂ) ^ _) (φ y),
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · rw [hZ, Submodule.span_le]
    rintro _ ⟨⟨r, j⟩, rfl⟩
    refine mem_fixZ.2 ?_
    obtain ⟨z₁, hz₁, z₂, hz₂, s, hr⟩ := roughMerge_Z_check m r j
    have hz : ∀ c, (hgpHZ (openRepCheck (2 * m + 1)) (openRepCheck m)).row (r, j) ⬝ᵥ
        seamCheck m c = 0 := fun c => by
      rw [dotProduct_comm]
      exact LinearCode.mem_dual.1 ((roughMergeCode m).C_Z_le_C_X_dual
        (LinearCode.row_mem_ofGenerator _ (r, j))) _ (LinearCode.row_mem_ofGenerator _ _)
    have hf : Pauli.toMatrix (Pauli.ofZ
        ((hgpHZ (openRepCheck (2 * m + 1)) (openRepCheck m)).row (r, j))) *ᵥ φ = φ := by
      refine ofZ_mulVec_synProj _ _ hz ?_
      rw [hr]
      exact ofZ_glue_mulVec_seamGlue hz₁ hz₂ s h₁ h₂
    rw [mulVec_mulVec, ← map_mul, ← GenPauli.ofZ_add, add_comm _ e, GenPauli.ofZ_add, map_mul,
      ← mulVec_mulVec, hf]

/-- **Pairing along the seam.** If the number of defects is even, the chain on the seam that joins
the first defect to the second, the third to the fourth, and so on has the defects as end points. -/
theorem exists_seam_pairing (t : Fin (m + 1) → F2) (ht : ∑ c, t c = 0) :
    ∃ s : Fin m → F2,
      roughHX m *ᵥ glue m 0 0 s = fun p => if p.1.val = m then t p.2 else 0 := by
  let g : ℕ → F2 := fun k => ∑ c : Fin (m + 1) with c.val ≤ k, t c
  have hg : ∀ c : Fin (m + 1), 0 < c.val → g c.val = g (c.val - 1) + t c := by
    intro c hc
    have h1 : ({d : Fin (m + 1) | d.val ≤ c.val} : Finset (Fin (m + 1))) =
        insert c ({d | d.val ≤ c.val - 1} : Finset _) := by
      ext d
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    change ∑ d with d.val ≤ c.val, t d = _
    rw [h1, sum_insert fun h => by have := (mem_filter.1 h).2; omega, add_comm]
  have hg0 : g 0 = t 0 := by
    have h1 : ({d : Fin (m + 1) | d.val ≤ 0} : Finset (Fin (m + 1))) = {0} := by
      ext d
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_zero]
      omega
    change ∑ d with d.val ≤ 0, t d = _
    rw [h1, sum_singleton]
  have hgm : g m = 0 := by
    have h1 : ({d : Fin (m + 1) | d.val ≤ m} : Finset (Fin (m + 1))) = univ :=
      filter_true_of_mem fun d _ => by omega
    change ∑ d with d.val ≤ m, t d = _
    rw [h1, ht]
  refine ⟨fun j => g j.val, ?_⟩
  funext ⟨i, c⟩
  have h1 : (roughHX m *ᵥ glue m 0 0 fun j => g j.val) (i, c) =
      ∑ i', ∑ j, (if i = i' then openRepCheck m j c else 0) *
        (if i'.val = m then g j.val else 0) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, roughHX,
      hgpHX_apply_inr, glue, Pi.zero_apply, dite_eq_ite, ite_self, mul_zero, sum_const_zero,
      zero_add]
    refine sum_congr rfl fun i' _ => sum_congr rfl fun j _ => ?_
    congr 1
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [h1, sum_eq_single i (fun i' _ h => sum_eq_zero fun j _ => by
    rw [ite_eq_right h.symm, zero_mul]) (by simp)]
  simp only [ite_true]
  split_ifs with hi
  · have h2 := sum_mul_openRepCheck m g c
    simp only [mul_comm (openRepCheck m _ c)]
    rw [h2]
    have hc := c.isLt
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · have hc0 : c = 0 := Fin.ext h0
      subst hc0
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp only [Fin.val_zero, lt_irrefl, ite_false, add_zero]
        rw [← hg0, hgm]
      · simp only [Fin.val_zero, lt_irrefl, ite_false, hm, ite_true, zero_add, hg0]
    · have h3 := hg c h0
      by_cases hcm : c.val < m
      · rw [ite_eq_left h0, ite_eq_left hcm, h3, ← add_assoc, F2.add_self, zero_add]
      · have hcm' : c.val = m := by omega
        rw [ite_eq_left h0, ite_eq_right hcm, add_zero]
        rw [hcm', hgm] at h3
        rw [hcm']
        exact (CharTwo.add_eq_zero.1 h3.symm)
  · simp

end LatticeSurgery
