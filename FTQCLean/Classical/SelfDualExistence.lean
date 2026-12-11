/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.DoublyEven
import FTQCLean.Classical.TernarySelfDual
import FTQCLean.Classical.ReedMuller.ExtendedHammingDesign

/-!
# Which lengths admit self-dual codes

* A binary self-dual code of length `n` exists iff `n` is even
  (`LinearCode.exists_selfDual_binary_iff`).
* A doubly-even binary self-dual code of length `n` exists iff `8 ∣ n`
  (`LinearCode.exists_doublyEven_iff`).
* A ternary self-dual code of length `n` exists iff `4 ∣ n`
  (`LinearCode.exists_selfDual_ternary_iff`).

The necessity of the divisibility conditions is `LinearCode.eight_dvd_card` and
`LinearCode.Ternary.four_dvd_card` (Gleason–Pierce type arguments via the MacWilliams identity).
For sufficiency, direct sums of self-dual codes are self-dual (`LinearCode.dual_directSum`), and
weights add, so it suffices to have one code of each minimal length: the repetition code
`{00, 11}`, the extended Hamming code `[8, 4, 4]`, and the tetracode `[4, 2, 3]` over `𝔽₃`
spanned by `(1, 1, 1, 0)` and `(0, 1, 2, 1)`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 19, §§1–2.
-/

open Finset Module

namespace LinearCode

variable {K : Type*} [Field K]

section Constructions

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The direct sum of two codes, on the disjoint union of their coordinates. -/
def directSum (C : LinearCode K ι) (D : LinearCode K κ) : LinearCode K (ι ⊕ κ) :=
  C.comap (LinearMap.funLeft K K Sum.inl) ⊓ D.comap (LinearMap.funLeft K K Sum.inr)

omit [Fintype ι] [Fintype κ] in
theorem mem_directSum {C : LinearCode K ι} {D : LinearCode K κ} {x : ι ⊕ κ → K} :
    x ∈ directSum C D ↔ x ∘ Sum.inl ∈ C ∧ x ∘ Sum.inr ∈ D := Iff.rfl

theorem dotProduct_sum_type (x y : ι ⊕ κ → K) :
    x ⬝ᵥ y = (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- **The dual of a direct sum is the direct sum of the duals.** -/
theorem dual_directSum (C : LinearCode K ι) (D : LinearCode K κ) :
    (directSum C D).dual = directSum C.dual D.dual := by
  ext y
  constructor
  · intro hy
    refine ⟨Submodule.mem_comap.2 (mem_dual.2 fun x hx => ?_),
      Submodule.mem_comap.2 (mem_dual.2 fun x hx => ?_)⟩
    · have := mem_dual.1 hy (Sum.elim x 0)
        (by rw [mem_directSum, Sum.elim_comp_inl, Sum.elim_comp_inr]; exact ⟨hx, D.zero_mem⟩)
      rw [dotProduct_sum_type] at this
      change x ⬝ᵥ (y ∘ Sum.inl) = 0
      simpa using this
    · have := mem_dual.1 hy (Sum.elim 0 x)
        (by rw [mem_directSum, Sum.elim_comp_inl, Sum.elim_comp_inr]; exact ⟨C.zero_mem, hx⟩)
      rw [dotProduct_sum_type] at this
      change x ⬝ᵥ (y ∘ Sum.inr) = 0
      simpa using this
  · rintro ⟨h1, h2⟩
    rw [mem_dual]
    intro z hz
    have a := mem_dual.1 h1 _ hz.1
    have b := mem_dual.1 h2 _ hz.2
    change (z ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) = 0 at a
    change (z ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) = 0 at b
    rw [dotProduct_sum_type, a, b, add_zero]

theorem IsSelfDual.directSum {C : LinearCode K ι} {D : LinearCode K κ} (hC : C.IsSelfDual)
    (hD : D.IsSelfDual) : (directSum C D).IsSelfDual := by
  unfold IsSelfDual at *
  rw [dual_directSum, hC, hD]

theorem hammingNorm_sum_type [DecidableEq K] (x : ι ⊕ κ → K) :
    hammingNorm x = hammingNorm (x ∘ Sum.inl) + hammingNorm (x ∘ Sum.inr) := by
  classical
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Function.comp]

/-- Relabel the coordinates of a code along an equivalence. -/
def reindex (e : ι ≃ κ) (C : LinearCode K ι) : LinearCode K κ :=
  C.comap (LinearMap.funLeft K K e)

omit [Fintype ι] [Fintype κ] in
theorem mem_reindex {e : ι ≃ κ} {C : LinearCode K ι} {x : κ → K} :
    x ∈ reindex e C ↔ x ∘ e ∈ C := Iff.rfl

theorem dotProduct_comp_equiv (e : ι ≃ κ) (x y : κ → K) : (x ∘ e) ⬝ᵥ (y ∘ e) = x ⬝ᵥ y := by
  simp only [dotProduct, Function.comp]
  exact e.sum_comp fun j => x j * y j

theorem dual_reindex (e : ι ≃ κ) (C : LinearCode K ι) :
    (reindex e C).dual = reindex e C.dual := by
  ext y
  rw [mem_dual, mem_reindex, mem_dual]
  constructor
  · intro h c hc
    have := h (c ∘ e.symm) (by rw [mem_reindex]; simpa [Function.comp_assoc] using hc)
    rw [← dotProduct_comp_equiv e] at this
    simpa [Function.comp_assoc] using this
  · intro h x hx
    rw [← dotProduct_comp_equiv e]
    exact h _ hx

theorem IsSelfDual.reindex {C : LinearCode K ι} (e : ι ≃ κ) (hC : C.IsSelfDual) :
    (reindex e C).IsSelfDual := by
  unfold IsSelfDual at *
  rw [dual_reindex, hC]

theorem hammingNorm_comp_equiv [DecidableEq K] (e : ι ≃ κ) (x : κ → K) :
    hammingNorm (x ∘ e) = hammingNorm x := by
  classical
  simp only [hammingNorm, card_filter, Function.comp]
  exact e.sum_comp fun j => if x j ≠ 0 then 1 else 0

/-- A self-orthogonal code of half the length is self-dual. -/
theorem isSelfDual_of_le_dual {C : LinearCode K ι} (h : C ≤ C.dual)
    (hdim : 2 * finrank K C = Fintype.card ι) : C.IsSelfDual := by
  have := finrank_dual_add_finrank C
  exact (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm

theorem isSelfDual_bot_fin_zero : (⊥ : LinearCode K (Fin 0)).IsSelfDual :=
  isSelfDual_of_le_dual bot_le (by simp)

end Constructions

/-- Iterate a self-dual code of length `m` to get one of every length `m k`, with a property of
words that holds for the base code and is additive over direct sums. -/
theorem exists_selfDual_mul [DecidableEq K] {m : ℕ} (P : ℕ → Prop) (hP0 : P 0)
    (hPadd : ∀ a b, P a → P b → P (a + b)) {C₀ : LinearCode K (Fin m)} (hC₀ : C₀.IsSelfDual)
    (hP : ∀ x ∈ C₀, P (hammingNorm x)) (k : ℕ) :
    ∃ C : LinearCode K (Fin (m * k)), C.IsSelfDual ∧ ∀ x ∈ C, P (hammingNorm x) := by
  induction k with
  | zero =>
    refine ⟨reindex (finCongr (by simp)) ⊥,
      isSelfDual_bot_fin_zero.reindex _, fun x hx => ?_⟩
    rw [mem_reindex, Submodule.mem_bot] at hx
    rw [← hammingNorm_comp_equiv (finCongr (by simp : m * 0 = 0)).symm x]
    have : x ∘ (finCongr (by simp : m * 0 = 0)).symm = 0 := by
      funext i
      exact i.elim0
    rw [this, hammingNorm_zero]
    exact hP0
  | succ k ih =>
    obtain ⟨C, hC, hCP⟩ := ih
    let e : Fin (m * k) ⊕ Fin m ≃ Fin (m * (k + 1)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    refine ⟨reindex e (directSum C C₀), (hC.directSum hC₀).reindex e, fun x hx => ?_⟩
    rw [mem_reindex, mem_directSum] at hx
    rw [← hammingNorm_comp_equiv e, hammingNorm_sum_type]
    exact hPadd _ _ (hCP _ hx.1) (hP _ hx.2)

/-- Transport a code along `Fintype.card ι = m`. -/
theorem exists_fin_of_card [DecidableEq K] {ι : Type*} [Fintype ι] {m : ℕ} (h : Fintype.card ι = m)
    (P : ℕ → Prop) {C : LinearCode K ι} (hC : C.IsSelfDual) (hP : ∀ x ∈ C, P (hammingNorm x)) :
    ∃ C' : LinearCode K (Fin m), C'.IsSelfDual ∧ ∀ x ∈ C', P (hammingNorm x) := by
  let e : ι ≃ Fin m := Fintype.equivFinOfCardEq h
  refine ⟨reindex e C, hC.reindex e, fun x hx => ?_⟩
  rw [← hammingNorm_comp_equiv e]
  exact hP _ hx

/-! ### Binary self-dual codes -/

/-- The repetition code `{00, 11}`. -/
def rep2 : LinearCode (ZMod 2) (Fin 2) := Submodule.span (ZMod 2) {![1, 1]}

theorem rep2_isSelfDual : rep2.IsSelfDual := by
  refine isSelfDual_of_le_dual ?_ ?_
  · rw [rep2, Submodule.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, mem_dual]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp [dotProduct, Fin.sum_univ_two]
    ring_nf
    rw [show (2 : ZMod 2) = 0 from rfl, mul_zero]
  · rw [rep2, finrank_span_singleton (by decide)]
    rfl

/-- **A binary self-dual code of length `n` exists iff `n` is even.** -/
theorem exists_selfDual_binary_iff (n : ℕ) :
    (∃ C : LinearCode (ZMod 2) (Fin n), C.IsSelfDual) ↔ Even n := by
  constructor
  · rintro ⟨C, hC⟩
    have := finrank_dual_add_finrank C
    rw [hC, Fintype.card_fin] at this
    exact ⟨_, this.symm⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨C, hC, -⟩ := exists_selfDual_mul (fun _ => True) trivial (fun _ _ _ _ => trivial)
      rep2_isSelfDual (fun _ _ => trivial) k
    exact ⟨reindex (finCongr (by ring)) C, hC.reindex _⟩

/-- **A doubly-even binary self-dual code of length `n` exists iff `8 ∣ n`.** -/
theorem exists_doublyEven_iff (n : ℕ) :
    (∃ C : LinearCode (ZMod 2) (Fin n), C.IsSelfDual ∧ ∀ x ∈ C, 4 ∣ hammingNorm x) ↔
      8 ∣ n := by
  constructor
  · rintro ⟨C, hC, h4⟩
    simpa using eight_dvd_card hC h4
  · rintro ⟨k, rfl⟩
    obtain ⟨C₀, hC₀, hP₀⟩ := exists_fin_of_card ExtendedHammingDesign.card_index
      (fun w => 4 ∣ w) ExtendedHammingDesign.isSelfDual
      fun x hx => ExtendedHammingDesign.four_dvd hx
    exact exists_selfDual_mul (fun w => 4 ∣ w) (dvd_zero 4) (fun _ _ => dvd_add) hC₀ hP₀ k

/-! ### Ternary self-dual codes -/

/-- The tetracode `[4, 2, 3]` over `𝔽₃`. -/
def tetracode : LinearCode (ZMod 3) (Fin 4) :=
  Submodule.span (ZMod 3) {![1, 1, 1, 0], ![0, 1, 2, 1]}

theorem tetracode_isSelfDual : tetracode.IsSelfDual := by
  refine isSelfDual_of_le_dual ?_ ?_
  · rw [tetracode, Submodule.span_le]
    have hdual : ∀ v ∈ ({![1, 1, 1, 0], ![0, 1, 2, 1]} : Set (Fin 4 → ZMod 3)),
        ∀ w ∈ ({![1, 1, 1, 0], ![0, 1, 2, 1]} : Set (Fin 4 → ZMod 3)), w ⬝ᵥ v = 0 := by
      intro v hv w hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> decide
    intro v hv
    rw [SetLike.mem_coe, mem_dual]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ v = 0) (fun w hw => hdual v hv w hw)
      (by simp) (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_dotProduct, hb, smul_zero]) hx
  · have hli : LinearIndependent (ZMod 3)
        (![![1, 1, 1, 0], ![0, 1, 2, 1]] : Fin 2 → Fin 4 → ZMod 3) := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 : s = 0 := by simpa using congrFun h 0
      have h1 : s + t = 0 := by simpa using congrFun h 1
      exact ⟨h0, by simpa [h0] using h1⟩
    have := finrank_span_eq_card hli
    rw [tetracode, show ({![1, 1, 1, 0], ![0, 1, 2, 1]} : Set (Fin 4 → ZMod 3)) =
      Set.range ![![1, 1, 1, 0], ![0, 1, 2, 1]] by
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
        rfl, this]
    rfl

/-- **A ternary self-dual code of length `n` exists iff `4 ∣ n`.** -/
theorem exists_selfDual_ternary_iff (n : ℕ) :
    (∃ C : LinearCode (ZMod 3) (Fin n), C.IsSelfDual) ↔ 4 ∣ n := by
  constructor
  · rintro ⟨C, hC⟩
    simpa using Ternary.four_dvd_card hC
  · rintro ⟨k, rfl⟩
    obtain ⟨C, hC, -⟩ := exists_selfDual_mul (fun _ => True) trivial (fun _ _ _ _ => trivial)
      tetracode_isSelfDual (fun _ _ => trivial) k
    exact ⟨C, hC⟩

end LinearCode
