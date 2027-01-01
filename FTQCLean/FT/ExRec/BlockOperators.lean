/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.MultiBlock

/-!
# Operators on the blocks of a register

The register of a circuit encoded block by block is a product `B → Y` of the registers of the
blocks. This file collects the calculus of operators on one block (`BlockCode.place1`) and of
product operators (`Matrix.piKron`) used for exRecs of several blocks (Gottesman, Section 14.1):

* conjugation by a product of decoders (`piKron_place1_conj`, `piKron_placeOn_conj`), which may
  differ from block to block;
* the regrouping of the decoded register `B → Lb × Rb` as a logical and a syndrome register
  (`piKron_kronecker_submatrix`, `place1_kronecker_place1`);
* filters on the blocks of a set combine (`piKron_ite_kronecker_mul_eq`);
* maps on distinct blocks compose to product operators (`listComp_op_eq_piKron`): this is how the
  EC gadgets following a location compose.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6 and Section 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace BlockCode

variable {B : Type} [Fintype B]

/-- The decoded register of the blocks `B` regrouped as logical and syndrome registers. -/
abbrev pairEquiv (B Lb Rb : Type) : (B → Lb × Rb) ≃ (B → Lb) × (B → Rb) :=
  Equiv.arrowProdEquivProdArrow B (fun _ => Lb) (fun _ => Rb)

/-- **Products of Kronecker products are Kronecker products of products**: after regrouping the
decoded register of the blocks, `⨂ b, (U b ⊗ A b) = (⨂ b, U b) ⊗ (⨂ b, A b)`. -/
theorem piKron_kronecker_submatrix {Lb Rb Lb' Rb' : Type} (U : B → Matrix Lb' Lb ℂ)
    (A : B → Matrix Rb' Rb ℂ) :
    (piKron fun b => U b ⊗ₖ A b).submatrix (pairEquiv B Lb' Rb').symm (pairEquiv B Lb Rb).symm =
      piKron U ⊗ₖ piKron A := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  simp only [submatrix_apply, piKron_apply, kroneckerMap_apply]
  exact Finset.prod_mul_distrib

/-- A product operator on the second factors, as a product operator of the pairs. -/
theorem one_kronecker_piKron {Lb Rb : Type} [DecidableEq Lb] (A : B → Matrix Rb Rb ℂ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ piKron A =
      (piKron fun b => (1 : Matrix Lb Lb ℂ) ⊗ₖ A b).submatrix (pairEquiv B Lb Rb).symm
        (pairEquiv B Lb Rb).symm := by
  rw [piKron_kronecker_submatrix, piKron_one]

variable [DecidableEq B]

/-- **An operator on one block**: `N` on the block `b`, the identity on the others. -/
def place1 {Y : Type} [DecidableEq Y] (b : B) (N : Matrix Y Y ℂ) : Matrix (B → Y) (B → Y) ℂ :=
  piKron (Function.update (fun _ => (1 : Matrix Y Y ℂ)) b N)

variable {Y W : Type} [DecidableEq Y]

omit [Fintype B] in
theorem update_one_eq_ite (b : B) (N : Matrix Y Y ℂ) :
    Function.update (fun _ => (1 : Matrix Y Y ℂ)) b N = fun c => if c ∈ ({b} : Finset B) then N
      else 1 := by
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

/-- An operator on the block `b` is supported on `b`. -/
theorem isSupportedOn_place1 (b : B) (N : Matrix Y Y ℂ) :
    (place1 b N).IsSupportedOn ({b} : Finset B) := by
  rw [place1, update_one_eq_ite]
  exact Matrix.isSupportedOn_piKron_ite {b} fun _ => N

/-- The identity of one block is the identity. -/
theorem place1_one (b : B) : place1 b (1 : Matrix Y Y ℂ) = 1 := by
  rw [place1, Function.update_eq_self_iff.2 rfl, piKron_one]

/-- The adjoint of an operator on one block. -/
theorem place1_conjTranspose (b : B) (N : Matrix Y Y ℂ) : (place1 b N)ᴴ = place1 b Nᴴ := by
  rw [place1, place1, piKron_conjTranspose]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

/-- A scalar multiple of an operator on one block. -/
theorem place1_smul (b : B) (c : ℂ) (N : Matrix Y Y ℂ) : place1 b (c • N) = c • place1 b N :=
  piKron_update_smul (X := fun _ => Y) (Y := fun _ => Y) _ b c N

variable [Fintype Y]

/-- A product operator times an operator on one block. -/
theorem place1_mul_piKron (b : B) (N : Matrix Y Y ℂ) (K : B → Matrix Y Y ℂ) :
    place1 b N * piKron K = piKron (Function.update K b (N * K b)) := by
  rw [place1, piKron_mul]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

/-- The product of two operators on one block. -/
theorem place1_mul (b : B) (N N' : Matrix Y Y ℂ) :
    place1 b N * place1 b N' = place1 b (N * N') := by
  rw [show place1 b N' = piKron (Function.update (fun _ => (1 : Matrix Y Y ℂ)) b N') from rfl,
    place1_mul_piKron, place1]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

/-- **An operator on one block, in decoded coordinates**: for decoders `D c` with `D c D c† = 1`,
`(⨂ c, D c) (N on b) (⨂ c, D c)† = (D b N D b†) on b`. -/
theorem piKron_place1_conj [DecidableEq W] {D : B → Matrix W Y ℂ} (hD : ∀ c, D c * (D c)ᴴ = 1)
    (b : B) (N : Matrix Y Y ℂ) :
    piKron D * place1 b N * (piKron D)ᴴ = place1 b (D b * N * (D b)ᴴ) := by
  rw [place1, piKron_mul, piKron_conjTranspose, piKron_mul, place1]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc, hD]

/-- A product operator split along a set `S` of blocks. -/
theorem piKron_eq_cut {X Z : Type} (S : Finset B) (K : B → Matrix X Z ℂ) :
    piKron K = (piKron (fun c : {c // c ∈ S} => K c) ⊗ₖ
      piKron (fun c : {c // c ∉ S} => K c)).submatrix (Register.cut (fun _ => X) S)
        (Register.cut (fun _ => Z) S) := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, piKron_apply, Register.cut_apply_fst,
    Register.cut_apply_snd]
  convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ S) fun c => K c (x c) (y c)).symm

/-- An operator on one block between two product operators. -/
theorem piKron_place1_piKron (K₁ K₂ : B → Matrix Y Y ℂ) (b : B) (X : Matrix Y Y ℂ) :
    piKron K₁ * place1 b X * piKron K₂ =
      piKron (Function.update (fun c => K₁ c * K₂ c) b (K₁ b * X * K₂ b)) := by
  rw [Matrix.mul_assoc, place1_mul_piKron, piKron_mul]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp [Matrix.mul_assoc]
  · simp [hc]

omit [Fintype Y] in
theorem placeOn_eq_submatrix (S : Finset B)
    (M : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ) :
    placeOn (X := fun _ => Y) S M =
      (M ⊗ₖ (1 : Matrix ({c // c ∉ S} → Y) ({c // c ∉ S} → Y) ℂ)).submatrix
        (Register.cut (fun _ => Y) S) (Register.cut (fun _ => Y) S) :=
  rfl

/-- **An operator on a set of blocks, in decoded coordinates**: for decoders `D c` with
`D c D c† = 1`, `(⨂ c, D c) (M ⊗ 1) (⨂ c, D c)† = ((⨂_{c ∈ S} D c) M (⨂_{c ∈ S} D c)†) ⊗ 1`. -/
theorem piKron_placeOn_conj [DecidableEq W] {D : B → Matrix W Y ℂ} (hD : ∀ c, D c * (D c)ᴴ = 1)
    (S : Finset B) (M : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ) :
    piKron D * placeOn (X := fun _ => Y) S M * (piKron D)ᴴ =
      placeOn (X := fun _ => W) S (piKron (fun c : {c // c ∈ S} => D c) * M *
        (piKron fun c : {c // c ∈ S} => D c)ᴴ) := by
  have hc : (piKron fun c : {c // c ∉ S} => D c) * (piKron fun c : {c // c ∉ S} => D c)ᴴ = 1 := by
    rw [piKron_conjTranspose, piKron_mul]
    simp only [hD, piKron_one]
  rw [piKron_eq_cut S D, placeOn_eq_submatrix, placeOn_eq_submatrix,
    conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hc]

/-- **An operator on a set of blocks of the form `U ⊗ A` in regrouped local coordinates** is,
in regrouped global coordinates, `(U ⊗ 1) ⊗ (A ⊗ 1)`. -/
theorem placeOn_submatrix_kronecker {Lb Rb : Type} [DecidableEq Lb] [DecidableEq Rb]
    (S : Finset B) (U : Matrix ({c // c ∈ S} → Lb) ({c // c ∈ S} → Lb) ℂ)
    (A : Matrix ({c // c ∈ S} → Rb) ({c // c ∈ S} → Rb) ℂ) :
    (placeOn (X := fun _ => Lb × Rb) S ((U ⊗ₖ A).submatrix (pairEquiv _ Lb Rb)
        (pairEquiv _ Lb Rb))).submatrix (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm =
      placeOn (X := fun _ => Lb) S U ⊗ₖ placeOn (X := fun _ => Rb) S A := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  simp only [submatrix_apply, kroneckerMap_apply, placeOn_apply]
  have hiff : (∀ v ∉ S,
      ((pairEquiv B Lb Rb).symm (l, s)) v = ((pairEquiv B Lb Rb).symm (l', s')) v) ↔
      (∀ v ∉ S, l v = l' v) ∧ ∀ v ∉ S, s v = s' v := by
    simp only [Equiv.arrowProdEquivProdArrow_symm_apply, Prod.mk.injEq]
    exact ⟨fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩,
      fun h v hv => ⟨h.1 v hv, h.2 v hv⟩⟩
  by_cases h1 : ∀ v ∉ S, l v = l' v
  · by_cases h2 : ∀ v ∉ S, s v = s' v
    · rw [ite_eq_left (hiff.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      rfl
    · rw [ite_eq_right (fun h => h2 (hiff.1 h).2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 (hiff.1 h).1), ite_eq_right h1, zero_mul]

/-! ### Operators with a logical and a syndrome factor -/

section Filters

variable {Lb Rb : Type} [DecidableEq Lb] [DecidableEq Rb]

/-- **A logical and a syndrome operator on the block `b`**, in regrouped coordinates. -/
theorem place1_kronecker_place1 (b : B) (P : Matrix Lb Lb ℂ) (F : Matrix Rb Rb ℂ) :
    place1 b P ⊗ₖ place1 b F =
      (place1 b (P ⊗ₖ F)).submatrix (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm := by
  rw [place1, place1, ← piKron_kronecker_submatrix, place1]
  congr 2
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

/-- A product over the blocks of `insert b S`, one factor split off. -/
theorem piKron_ite_insert {S : Finset B} {b : B} (hb : b ∉ S) (φ : B → Matrix Y Y ℂ) :
    (piKron fun c => if c ∈ insert b S then φ c else 1) =
      place1 b (φ b) * piKron fun c => if c ∈ S then φ c else 1 := by
  rw [place1, piKron_mul]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp [hb]
  · simp [hc, Finset.mem_insert]

variable [Fintype Lb] [Fintype Rb]

/-- **Filters on the blocks of a set combine**, with a logical and a syndrome factor on each
block. -/
theorem piKron_ite_kronecker_mul_eq {S : Finset B} (φ : B → Matrix Lb Lb ℂ)
    (ψ : B → Matrix Rb Rb ℂ) {X : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ}
    (h : ∀ b ∈ S, (place1 b (φ b) ⊗ₖ place1 b (ψ b)) * X = X) :
    ((piKron fun b => if b ∈ S then φ b else 1) ⊗ₖ piKron fun b => if b ∈ S then ψ b else 1) *
      X = X := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, piKron_one, one_kronecker_one, Matrix.one_mul]
  | insert b S hb ih =>
    rw [piKron_ite_insert hb, piKron_ite_insert hb, mul_kronecker_mul, Matrix.mul_assoc,
      ih fun c hc => h c (Finset.mem_insert_of_mem hc), h b (Finset.mem_insert_self b S)]

end Filters

/-- A product of operators on the blocks of `S` fixing a vector fixes it. -/
theorem piKron_ite_mulVec_eq {S : Finset B} (φ : B → Matrix Y Y ℂ) {v : (B → Y) → ℂ}
    (h : ∀ b ∈ S, place1 b (φ b) *ᵥ v = v) :
    (piKron fun b => if b ∈ S then φ b else 1) *ᵥ v = v := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, ↓reduceIte, piKron_one, one_mulVec]
  | insert b S hb ih =>
    rw [piKron_ite_insert hb, ← mulVec_mulVec, ih fun c hc => h c (Finset.mem_insert_of_mem hc),
      h b (Finset.mem_insert_self b S)]

/-! ### Compositions of maps on distinct blocks -/

/-- **Maps on distinct blocks compose to product operators.** Let every Kraus operator of the
map `K k` be the identity, for `lb k = none`, or an operator `N` with the property `p k N` on the
block `c`, for `lb k = some c`, embedded in the register `X` by a multiplicative map `f`. If the
maps `k ∈ s` are on distinct blocks, the Kraus operators of their composition are the operators
`f (⨂ c, M c)`, where `M c` is the identity or an operator with the property of a map of `s` on
the block `c`. -/
theorem listComp_op_eq_piKron {X Lk : Type} [Fintype X] [DecidableEq X]
    (f : Matrix (B → Y) (B → Y) ℂ →* Matrix X X ℂ) {K : Lk → HilbertStrip.KFam X}
    {lb : Lk → Option B} {p : Lk → Matrix Y Y ℂ → Prop}
    (h : ∀ k a, (lb k = none ∧ (K k).op a = 1) ∨
      ∃ c N, lb k = some c ∧ (K k).op a = f (place1 c N) ∧ p k N)
    {s : Finset Lk} (hs : ∀ k ∈ s, ∀ k' ∈ s, lb k = lb k' → k = k')
    (a : (HilbertStrip.KFam.listComp (s.toList.map K)).idx) :
    ∃ M : B → Matrix Y Y ℂ, (HilbertStrip.KFam.listComp (s.toList.map K)).op a = f (piKron M) ∧
      ∀ c, M c = 1 ∨ ∃ k ∈ s, lb k = some c ∧ p k (M c) := by
  have key : ∀ l : List Lk, l.Nodup → (∀ k ∈ l, k ∈ s) →
      ∀ a : (HilbertStrip.KFam.listComp (l.map K)).idx, ∃ M : B → Matrix Y Y ℂ,
        (HilbertStrip.KFam.listComp (l.map K)).op a = f (piKron M) ∧
        ∀ c, M c = 1 ∨ ∃ k ∈ l, lb k = some c ∧ p k (M c) := by
    intro l
    induction l with
    | nil =>
      intro _ _ a
      exact ⟨fun _ => 1, by rw [piKron_one, map_one]; rfl, fun _ => Or.inl rfl⟩
    | cons k₀ l ih =>
      intro hnd hsub a
      obtain ⟨M, hM, hMc⟩ := ih (List.nodup_cons.1 hnd).2
        (fun k hk => hsub k (List.mem_cons_of_mem _ hk)) a.1
      change ∃ M : B → Matrix Y Y ℂ,
        (K k₀).op a.2 * (HilbertStrip.KFam.listComp (l.map K)).op a.1 = f (piKron M) ∧ _
      rw [hM]
      rcases h k₀ a.2 with ⟨-, h1⟩ | ⟨b, N, hb, hN, hp⟩
      · exact ⟨M, by rw [h1, Matrix.one_mul], fun c => (hMc c).imp_right
          fun ⟨k, hk, h⟩ => ⟨k, List.mem_cons_of_mem _ hk, h⟩⟩
      · have hM0 : M b = 1 := (hMc b).resolve_right fun ⟨k, hk, hkb, _⟩ =>
          (List.nodup_cons.1 hnd).1 (hs k (hsub k (List.mem_cons_of_mem _ hk)) k₀
            (hsub k₀ List.mem_cons_self) (hkb.trans hb.symm) ▸ hk)
        refine ⟨Function.update M b N, ?_, fun c => ?_⟩
        · rw [hN, ← map_mul, place1_mul_piKron, hM0, Matrix.mul_one]
        · by_cases hc : c = b
          · subst hc
            exact Or.inr ⟨k₀, List.mem_cons_self, hb, by rwa [Function.update_self]⟩
          · rw [Function.update_of_ne hc]
            exact (hMc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, List.mem_cons_of_mem _ hk, h⟩
  obtain ⟨M, hM, hMc⟩ := key s.toList (Finset.nodup_toList s)
    (fun k hk => Finset.mem_toList.1 hk) a
  exact ⟨M, hM, fun c => (hMc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, Finset.mem_toList.1 hk, h⟩⟩

end BlockCode

end HilbertMB
