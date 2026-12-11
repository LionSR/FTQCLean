/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCPTower

/-!
# A CSS frame of the Steane code and the decoded transversal `Z` readout

The \*-decoder of the Steane code (`HilbertMB.Stab.blockCode`) is built from a frame: a table
`dec s` of corrections, one for each syndrome. The transversal `Z` measurement of a block,
followed by the classical Hamming decoding of the record (`PauliFrame.TInjection.decodeBit`),
reads the logical `Z` of the block **in the \*-decoded coordinates** provided the `X` part of
every correction of the table is a coset leader of the Hamming code (weight at most one). A frame
of least weight need not have this property (`Y₁ X₂` and `X₃ Z₁` have the same syndrome and the
same weight), so we build one that has it.

## Main definitions

* `HilbertMB.Stab.hamLeader`: the coset leader of a syndrome of the `[7, 4, 3]` Hamming code.
* `HilbertMB.Stab.cssFrame`: from any frame of the Steane code, the frame with the same logical
  operators and generators whose correction table is the CSS table `X^{a} Z^{b}`, `a` and `b`
  the coset leaders of the two classical syndromes.

## Main results

* `HilbertMB.Stab.cssFrame_isMinWeight`: the CSS table has least weight.
* `HilbertMB.Stab.exists_cssFrame_transversal`: frames of least weight with the transversal
  logical operators `Z̄ = Z^⊗7`, `X̄ = X^⊗7` and an `X` part of weight at most one in every entry
  of the table exist.
* `HilbertMB.Stab.sum_embed_mul_star` (**the transversal `Z` readout of one block in decoded
  coordinates**): `∑ₛ |x, s⟩⟨x, s|` in decoded coordinates is the projector on the computational
  basis states whose Hamming-decoded parity is `x`.
* `HilbertMB.Stab.sum_gDec_conj_apply`: the same for the product \*-decoder of several blocks: the
  logical computational-basis readout of the decoded state, with the syndromes discarded, is the
  physical computational-basis readout followed by the Hamming decoding of every block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 3.4 (frames, p. 52–55), Definition 10.8 (the \*-decoder), Section 12.3
(transversal measurement of the Steane code, pp. 213–216).
-/

open Finset Matrix

namespace HilbertMB

namespace Stab

open Steane713 Hamming743 PauliFrame.TInjection

/-! ### Coset leaders of the Hamming code -/

/-- **The coset leader of the syndrome `s`** of the `[7, 4, 3]` Hamming code: a word of least
weight with check `s`. -/
noncomputable def hamLeader (s : Fin 3 → F2) : Fin 7 → F2 :=
  LinearCode.minWeightDecoder checkMatrix s

set_option maxRecDepth 100000 in
/-- Every syndrome of the Hamming code is the check of a word of weight at most one (the code is
perfect). -/
theorem exists_hammingNorm_le_one_check :
    ∀ s : Fin 3 → F2, ∃ e : Fin 7 → F2, hammingNorm e ≤ 1 ∧ checkMatrix *ᵥ e = s := by
  decide

set_option maxRecDepth 100000 in
/-- The Hamming code has no nonzero word of weight at most two. -/
theorem eq_zero_of_hammingNorm_le_two :
    ∀ u : Fin 7 → F2, hammingNorm u ≤ 2 → checkMatrix *ᵥ u = 0 → u = 0 := by
  decide

theorem checkMatrix_mulVec_hamLeader (s : Fin 3 → F2) : checkMatrix *ᵥ hamLeader s = s := by
  obtain ⟨e, -, he⟩ := exists_hammingNorm_le_one_check s
  exact LinearCode.mulVec_minWeightDecoder ⟨e, he⟩

theorem hammingNorm_hamLeader_le (s : Fin 3 → F2) : hammingNorm (hamLeader s) ≤ 1 := by
  obtain ⟨e, he1, he⟩ := exists_hammingNorm_le_one_check s
  exact (LinearCode.hammingNorm_minWeightDecoder_le he).trans he1

theorem hammingNorm_add_le' (u v : Fin 7 → F2) :
    hammingNorm (u + v) ≤ hammingNorm u + hammingNorm v := by
  unfold hammingNorm
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at hi ⊢
  by_contra h
  push Not at h
  rw [h.1, h.2, add_zero] at hi
  exact hi rfl

theorem f2_vec_add_self {α : Type*} (u : α → F2) : u + u = 0 :=
  funext fun i => PauliFrame.f2_add_self (u i)

/-- **A word of weight at most one is the coset leader of its syndrome.** -/
theorem hamLeader_check {e : Fin 7 → F2} (he : hammingNorm e ≤ 1) :
    hamLeader (checkMatrix *ᵥ e) = e := by
  have hl := hammingNorm_hamLeader_le (checkMatrix *ᵥ e)
  have h := eq_zero_of_hammingNorm_le_two (hamLeader (checkMatrix *ᵥ e) + e)
    ((hammingNorm_add_le' _ _).trans (by omega))
    (by rw [mulVec_add, checkMatrix_mulVec_hamLeader, f2_vec_add_self])
  calc hamLeader (checkMatrix *ᵥ e) = hamLeader (checkMatrix *ᵥ e) + e + e := by
        rw [add_assoc, f2_vec_add_self, add_zero]
    _ = e := by rw [h, zero_add]

theorem hamLeader_zero : hamLeader 0 = 0 := by
  have h := hamLeader_check (e := 0) (by rw [hammingNorm_zero]; omega)
  rwa [mulVec_zero] at h

/-! ### The CSS frame -/

/-- In the Steane code, a Pauli operator lies in the normalizer exactly when both of its parts are
words of the Hamming code. -/
theorem mem_normalizer_iff_check {P : Pauli (Fin 7)} :
    P ∈ Steane713.code.normalizer ↔ checkMatrix *ᵥ P.x = 0 ∧ checkMatrix *ᵥ P.z = 0 := by
  rw [Steane713.code, CSSCode.mem_normalizer_toStabCode, ← ofCheck_checkMatrix_eq_C_Z,
    ← ofCheck_checkMatrix_eq_C_X, LinearCode.mem_ofCheck, LinearCode.mem_ofCheck]

theorem f2_vec_add_eq_zero_iff {α : Type*} {u v : α → F2} : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    calc u = u + v + v := by rw [add_assoc, f2_vec_add_self, add_zero]
      _ = v := by rw [h, zero_add]
  · rintro rfl
    exact f2_vec_add_self u

variable {κ : Type}

/-- **Two Pauli operators have the same syndrome** in a frame of the Steane code exactly when
their `X` parts and their `Z` parts have the same classical Hamming syndromes. -/
theorem syndrome_eq_iff (F : Steane713.code.Frame (Fin 1) κ) {P P' : Pauli (Fin 7)} :
    F.syndrome P = F.syndrome P' ↔
      checkMatrix *ᵥ P.x = checkMatrix *ᵥ P'.x ∧ checkMatrix *ᵥ P.z = checkMatrix *ᵥ P'.z := by
  have h : Pauli.syndrome F.gen P = Pauli.syndrome F.gen P' ↔
      Pauli.syndrome F.gen (P * P') = 0 := by
    rw [Pauli.syndrome_mul, f2_vec_add_eq_zero_iff]
  change Pauli.syndrome F.gen P = Pauli.syndrome F.gen P' ↔ _
  rw [h, F.isBasis.isGeneratedBy.syndrome_eq_zero_iff,
    mem_normalizer_iff_check, GenPauli.mul_x, GenPauli.mul_z, mulVec_add, mulVec_add,
    f2_vec_add_eq_zero_iff, f2_vec_add_eq_zero_iff]

/-- **The CSS correction table**: for the syndrome `s`, the operator `X^{a} Z^{b}` whose parts are
the coset leaders of the classical syndromes of the parts of `F.dec s`. -/
noncomputable def cssDec (F : Steane713.code.Frame (Fin 1) κ) (s : κ → F2) : Pauli (Fin 7) :=
  ⟨hamLeader (checkMatrix *ᵥ (F.dec s).x), hamLeader (checkMatrix *ᵥ (F.dec s).z), 0⟩

theorem syndrome_cssDec (F : Steane713.code.Frame (Fin 1) κ) (s : κ → F2) :
    F.syndrome (cssDec F s) = s := by
  exact ((syndrome_eq_iff F).2 ⟨checkMatrix_mulVec_hamLeader _,
    checkMatrix_mulVec_hamLeader _⟩).trans (F.syndrome_dec s)

theorem cssDec_zero (F : Steane713.code.Frame (Fin 1) κ) : cssDec F 0 = 1 := by
  rw [cssDec, F.dec_zero, GenPauli.one_x, GenPauli.one_z, mulVec_zero, hamLeader_zero]
  rfl

/-- **The CSS frame of the Steane code**: the logical operators and the generators of `F`, with
the CSS correction table. -/
noncomputable def cssFrame (F : Steane713.code.Frame (Fin 1) κ) :
    Steane713.code.Frame (Fin 1) κ where
  toLogicalFrame := F.toLogicalFrame
  gen := F.gen
  isBasis := F.isBasis
  dec := cssDec F
  syndrome_dec := syndrome_cssDec F
  dec_zero := cssDec_zero F

@[simp]
theorem cssFrame_toLogicalFrame (F : Steane713.code.Frame (Fin 1) κ) :
    (cssFrame F).toLogicalFrame = F.toLogicalFrame :=
  rfl

theorem cssFrame_dec (F : Steane713.code.Frame (Fin 1) κ) (s : κ → F2) :
    (cssFrame F).dec s = cssDec F s :=
  rfl

/-- The `X` part of every correction of the CSS table has weight at most one. -/
theorem hammingNorm_cssFrame_dec_x (F : Steane713.code.Frame (Fin 1) κ) (s : κ → F2) :
    hammingNorm ((cssFrame F).dec s).x ≤ 1 :=
  hammingNorm_hamLeader_le _

theorem hammingNorm_le_weight_x (P : Pauli (Fin 7)) : hammingNorm P.x ≤ P.weight := by
  have h : (univ.filter fun i => P.x i ≠ 0) ⊆ Symp.support P.toSymp := fun i hi =>
    Symp.mem_support.2 (Or.inl (mem_filter.1 hi).2)
  exact card_le_card h

theorem hammingNorm_le_weight_z (P : Pauli (Fin 7)) : hammingNorm P.z ≤ P.weight := by
  have h : (univ.filter fun i => P.z i ≠ 0) ⊆ Symp.support P.toSymp := fun i hi =>
    Symp.mem_support.2 (Or.inr (mem_filter.1 hi).2)
  exact card_le_card h

theorem weight_le_hammingNorm_add (P : Pauli (Fin 7)) :
    P.weight ≤ hammingNorm P.x + hammingNorm P.z := by
  have h : Symp.support P.toSymp ⊆
      (univ.filter fun i => P.x i ≠ 0) ∪ univ.filter fun i => P.z i ≠ 0 := by
    intro i hi
    rcases Symp.mem_support.1 hi with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
  exact (card_le_card h).trans (card_union_le _ _)

/-- **The CSS table has least weight.** An operator of weight at most one has parts of weight at
most one, which are their own coset leaders; an operator of weight at least two weighs at least
as much as `X^{a} Z^{b}` with `a`, `b` of weight at most one. -/
theorem cssFrame_isMinWeight (F : Steane713.code.Frame (Fin 1) κ) : (cssFrame F).IsMinWeight := by
  intro E
  have hsyn : F.syndrome (F.dec (F.syndrome E)) = F.syndrome E := F.syndrome_dec _
  obtain ⟨hx, hz⟩ := (syndrome_eq_iff F).1 hsyn
  change (cssDec F (F.syndrome E)).weight ≤ E.weight
  have hD : cssDec F (F.syndrome E) =
      ⟨hamLeader (checkMatrix *ᵥ E.x), hamLeader (checkMatrix *ᵥ E.z), 0⟩ := by
    rw [cssDec, hx, hz]
  rw [hD]
  by_cases hE : E.weight ≤ 1
  · have h1 := hamLeader_check ((hammingNorm_le_weight_x E).trans hE)
    have h2 := hamLeader_check ((hammingNorm_le_weight_z E).trans hE)
    rw [h1, h2]
    exact le_rfl
  · refine (weight_le_hammingNorm_add _).trans ?_
    have := hammingNorm_hamLeader_le (checkMatrix *ᵥ E.x)
    have := hammingNorm_hamLeader_le (checkMatrix *ᵥ E.z)
    change hammingNorm (hamLeader _) + hammingNorm (hamLeader _) ≤ _
    omega

/-- **Frames of the Steane code for the transversal readout exist**: least weight, the transversal
logical operators, and an `X` part of weight at most one in every entry of the table. -/
theorem exists_cssFrame_transversal :
    ∃ F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank), F.zbar 0 = logicalZ ∧
      F.xbar 0 = logicalX ∧
      F.IsMinWeight ∧ ∀ s, hammingNorm (F.dec s).x ≤ 1 := by
  obtain ⟨F, hZ, hX, -⟩ := HilbertStrip.CodeSim.exists_frame_transversal
  exact ⟨cssFrame F, hZ, hX, cssFrame_isMinWeight F, hammingNorm_cssFrame_dec_x F⟩

/-! ### The decoded readout of one block -/

set_option maxRecDepth 10000 in
theorem checkMatrix_mulVec_const : ∀ c : F2, checkMatrix *ᵥ (fun _ : Fin 7 => c) = 0 := by
  decide

set_option maxRecDepth 10000 in
theorem parity_const : ∀ c : F2, parity (fun _ : Fin 7 => c) = c := by
  decide

/-- **The amplitudes of the encoded zero state** of the Steane code (with `Z̄ = Z^⊗7`) vanish off
the even words of the Hamming code. -/
theorem zeroState_vec_eq_zero {F : Steane713.code.Frame (Fin 1) κ} (hZ : F.zbar 0 = logicalZ)
    (z : F.toLogicalFrame.ZeroState) {w : Fin 7 → F2}
    (hw : checkMatrix *ᵥ w ≠ 0 ∨ parity w ≠ 0) : z.vec w = 0 := by
  rcases hw with hw | hw
  · exact codeword_eq_zero z.mem_codeSpace hw
  · have h := congrFun (z.zbar_mulVec 0) w
    rw [hZ, PauliFrame.ECCircuit.toMatrix_mulVec_apply] at h
    have hdot : (logicalZ : Pauli (Fin 7)).z ⬝ᵥ (w + (logicalZ : Pauli (Fin 7)).x) = 1 := by
      simp only [logicalZ, GenPauli.ofZ, add_zero]
      rw [one_dotProduct]
      exact F2.eq_one_of_ne_zero hw
    rw [hdot, PauliFrame.ECCircuit.sgn_one] at h
    simp only [logicalZ, GenPauli.ofZ, add_zero, AddChar.map_zero_eq_one, one_mul] at h
    linear_combination -h / 2

theorem eq_zero_or_one : ∀ c : F2, c = 0 ∨ c = 1 := by
  decide

/-- The `X` part of the logical operator `X̄^x` of the Steane code with `X̄ = X^⊗7`. -/
theorem toHom_ofX_x {F : Steane713.code.Frame (Fin 1) κ} (hX : F.xbar 0 = logicalX)
    (x : Fin 1 → F2) :
    (F.toHom (Pauli.ofX x)).x = fun _ => x 0 := by
  rcases eq_zero_or_one (x 0) with h | h
  · have hx : x = 0 := funext fun i => by rw [Subsingleton.elim i 0, h]; rfl
    subst hx
    rw [GenPauli.ofX_zero, map_one, GenPauli.one_x]
    rfl
  · have hx : x = Pi.single 0 1 := funext fun i => by
      rw [Subsingleton.elim i 0, h, Pi.single_eq_same]
    subst hx
    rw [← GenPauli.X_def, StabCode.LogicalFrame.toHom_X, hX]
    funext i
    simp [logicalX, GenPauli.ofX]

/-- **The decoded logical value of every column of the decoding unitary**: the column `(x, s)` of
`embed` (the correction `dec s` applied to the encoded `|x⟩`) is supported on the words whose
Hamming-decoded parity is `x`, provided the `X` part of `dec s` has weight at most one. -/
theorem embed_apply_eq_zero {F : Steane713.code.Frame (Fin 1) κ} (hZ : F.zbar 0 = logicalZ)
    (hX : F.xbar 0 = logicalX) (hd : ∀ s, hammingNorm (F.dec s).x ≤ 1)
    (z : F.toLogicalFrame.ZeroState) {y : Fin 7 → F2} {x : Fin 1 → F2} (s : κ → F2)
    (h : decodeBit y ≠ x 0) : F.embed z y (x, s) = 0 := by
  by_contra hne
  rw [StabCode.Frame.embed_apply, PauliFrame.ECCircuit.toMatrix_mulVec_apply] at hne
  have h1 := right_ne_zero_of_mul hne
  rw [PauliFrame.ECCircuit.toMatrix_mulVec_apply, toHom_ofX_x hX] at h1
  have h2 := right_ne_zero_of_mul h1
  set a := (F.dec s).x
  set c : Fin 7 → F2 := fun _ => x 0
  have hw := mt (zeroState_vec_eq_zero hZ z) (by simpa using h2)
  push Not at hw
  obtain ⟨hw1, hw2⟩ := hw
  have hm : checkMatrix *ᵥ (y + a) = 0 := by
    have : y + a = y + a + c + c := by rw [add_assoc (y + a), f2_vec_add_self, add_zero]
    rw [this, mulVec_add, hw1, checkMatrix_mulVec_const, add_zero]
  have hy : y = (y + a) + a := by rw [add_assoc, f2_vec_add_self, add_zero]
  apply h
  rw [hy, decodeBit_add hm (hd s)]
  have : parity (y + a) = parity (y + a + c) + parity c := by
    rw [← parity_add, add_assoc (y + a), f2_vec_add_self, add_zero]
  rw [this, hw2, parity_const, zero_add]

/-- **The transversal `Z` readout of one block in decoded coordinates** (Gottesman, Section 12.3):
`∑ₛ |x, s⟩⟨x, s|`, pulled back by the decoding unitary, is the projector on the computational
basis states whose Hamming-decoded parity is `x`. -/
theorem sum_embed_mul_star [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
    (hZ : F.zbar 0 = logicalZ)
    (hX : F.xbar 0 = logicalX) (hd : ∀ s, hammingNorm (F.dec s).x ≤ 1)
    (z : F.toLogicalFrame.ZeroState) (y y' : Fin 7 → F2) (x : Fin 1 → F2) :
    ∑ s, F.embed z y (x, s) * star (F.embed z y' (x, s)) =
      if y = y' ∧ decodeBit y = x 0 then 1 else 0 := by
  have hU := congrFun (congrFun (F.embed_mul_conjTranspose z) y) y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hU
  simp only [conjTranspose_apply] at hU
  by_cases hy : decodeBit y = x 0
  · by_cases hy' : decodeBit y' = x 0
    · have hrest : ∀ x' : Fin 1 → F2, x' ≠ x →
          ∑ s, F.embed z y (x', s) * star (F.embed z y' (x', s)) = 0 := by
        intro x' hx'
        refine Finset.sum_eq_zero fun s _ => ?_
        have hne : decodeBit y ≠ x' 0 := by
          rw [hy]
          intro h0
          exact hx' (funext fun i => by rw [Subsingleton.elim i 0, h0])
        rw [embed_apply_eq_zero hZ hX hd z s hne, zero_mul]
      rw [Finset.sum_eq_single x (fun x' _ hx' => hrest x' hx') (by simp)] at hU
      rw [hU, Matrix.one_apply]
      by_cases hyy : y = y'
      · simp [hyy, hy']
      · simp [hyy]
    · rw [Finset.sum_eq_zero fun s _ => by
        rw [embed_apply_eq_zero hZ hX hd z s hy', star_zero, mul_zero]]
      rw [ite_eq_right]
      rintro ⟨rfl, h⟩
      exact hy' h
  · rw [Finset.sum_eq_zero fun s _ => by rw [embed_apply_eq_zero hZ hX hd z s hy, zero_mul]]
    rw [ite_eq_right (fun h => hy h.2)]

/-! ### The decoded readout of several blocks -/

variable {B : Type} [Fintype B] [DecidableEq B] [Fintype κ] [DecidableEq κ]

/-- **The decoded logical readout of several Steane blocks is the physical readout followed by
the Hamming decoding of every block**, as an identity of operators: for the product \*-decoder,
`∑_ρ ⟨x, ρ| G · |x, ρ⟩` has the matrix `[y = y'] [∀ b, decodeBit (y b) = x b]`. -/
theorem sum_gDec_mul_star {F : Steane713.code.Frame (Fin 1) κ} (hZ : F.zbar 0 = logicalZ)
    (hX : F.xbar 0 = logicalX) (hd : ∀ s, hammingNorm (F.dec s).x ≤ 1)
    (z : F.toLogicalFrame.ZeroState) (x : B → Fin 1 → F2) (y y' : B → Fin 7 → F2) :
    ∑ ρ : B → κ → F2, star ((blockCode F z).gDec B (x, ρ) y) * (blockCode F z).gDec B (x, ρ) y' =
      if y = y' ∧ ∀ b, decodeBit (y b) = x b 0 then 1 else 0 := by
  have hG : ∀ ρ : B → κ → F2, ∀ w : B → Fin 7 → F2,
      (blockCode F z).gDec B (x, ρ) w = ∏ b, star (F.embed z (w b) (x b, ρ b)) := by
    intro ρ w
    rfl
  simp only [hG, star_prod, star_star, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun b r => F.embed z (y b) (x b, r) * star (F.embed z (y' b) (x b, r)))]
  simp only [sum_embed_mul_star hZ hX hd z]
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨funext fun b => (h b (mem_univ b)).1, fun b => (h b (mem_univ b)).2⟩
  · rintro ⟨rfl, h⟩ b -
    exact ⟨rfl, h b⟩

/-- **The decoded logical readout of a state of several Steane blocks** (diagonal entries summed
over the syndromes) is the physical readout of the words whose Hamming-decoded parities are `x`. -/
theorem sum_gDec_conj_apply {F : Steane713.code.Frame (Fin 1) κ} (hZ : F.zbar 0 = logicalZ)
    (hX : F.xbar 0 = logicalX) (hd : ∀ s, hammingNorm (F.dec s).x ≤ 1)
    (z : F.toLogicalFrame.ZeroState) (x : B → Fin 1 → F2)
    (W : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :
    ∑ ρ : B → κ → F2, ((blockCode F z).gDec B * W * ((blockCode F z).gDec B)ᴴ) (x, ρ) (x, ρ) =
      ∑ y with ∀ b, decodeBit (y b) = x b 0, W y y := by
  set G := (blockCode F z).gDec B
  have h1 : ∀ ρ : B → κ → F2, (G * W * Gᴴ) (x, ρ) (x, ρ) =
      ∑ y, ∑ y', W y y' * (star (G (x, ρ) y') * G (x, ρ) y) := by
    intro ρ
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    ring
  calc ∑ ρ, (G * W * Gᴴ) (x, ρ) (x, ρ)
      = ∑ ρ, ∑ y, ∑ y', W y y' * (star (G (x, ρ) y') * G (x, ρ) y) := by simp only [h1]
    _ = ∑ y, ∑ y', W y y' * ∑ ρ, star (G (x, ρ) y') * G (x, ρ) y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ y, if ∀ b, decodeBit (y b) = x b 0 then W y y else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [G, sum_gDec_mul_star hZ hX hd z x]
        rw [Finset.sum_eq_single y]
        · by_cases h : ∀ b, decodeBit (y b) = x b 0 <;> simp [h]
        · intro y' _ hne
          rw [ite_eq_right (fun h => hne h.1), mul_zero]
        · simp
    _ = _ := (Finset.sum_filter _ _).symm

end Stab

end HilbertMB
