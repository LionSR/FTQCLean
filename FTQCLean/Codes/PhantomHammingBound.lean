/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.PhantomHilbert
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Uniform weight distribution and the Hamming bound for CSS phantom codes

arXiv:2601.20927 (phantom codes), App. `app:basics/weight`: Lemma
`prop:uniform_weight_distribution` and Thm. `thm:phantom_css_hamming_bound`.

For a CSS code `C` and `u ∈ C_Z^⊥`, the `X`-type physical operators implementing the logical
`X` class of `u` with weight `w` are the words `v ∈ u + C_X` with `|v| = w`
(`CSSCode.xClassWeight`; the source's `𝒫_{P̄, w}` for an `X`-type `P̄`, which in a CSS code
and CSS logical basis has a single weight vector `(w, 0, 0)`).

## Main results

* `CSSCode.IsPhantom.card_xClassWeight_eq`: **uniform weight distribution** (Lemma
  `prop:uniform_weight_distribution`, `X` sector): in a phantom code all nontrivial logical `X`
  classes have the same number of representatives of each weight. The `Z` sector follows by
  applying it to `C.dual` (`CSSCode.IsPhantom.dual`).
* `CSSCode.IsPhantom.card_nontrivialWeight_eq`: the weight-`d` words of `C_Z^⊥ \ C_X` number
  exactly `η (2^k - 1)`, where `η` is the size of one class.
* `CSSCode.IsPhantom.mul_le_choose`: `η (2^k - 1) ≤ C(n, d)`.
* `CSSCode.IsPhantom.two_pow_sub_one_le_packingNumber`: `2^k - 1 ≤ B(n, d)` whenever every
  nontrivial `X` class has a weight-`d` representative and `d ≤ d_X`.
* `CSSCode.IsPhantom.mul_le_packingNumber`: the printed bound `η (2^k - 1) ≤ B(n, d)`, under the
  additional hypothesis that every nonzero word of `C_Z^⊥` (stabilizers included) has weight at
  least `d`.

**Local fix (sector nondegeneracy):** the source's proof of
Thm. `thm:phantom_css_hamming_bound` asserts that two distinct weight-`d` representatives have a
sum of weight at least `d` "because the code has distance `d`". When the two representatives
implement the same logical class their sum is a stabilizer, whose weight the distance does not
bound (degenerate codes). `mul_le_packingNumber` therefore assumes that every nonzero word of
`C_Z^⊥` has weight at least `d`; without it the library proves the bound with `η` replaced by
`1` (`two_pow_sub_one_le_packingNumber`) and with `B(n, d)` replaced by `C(n, d)`
(`mul_le_choose`). Documented in `docs/paper-gaps/koh26_phantom_codes_scope.tex`.
-/

open Matrix Module Finset

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A qubit permutation preserves Hamming weights. -/
theorem hammingNorm_comp_perm (v : ι → F2) (σ : Equiv.Perm ι) :
    hammingNorm (v ∘ σ) = hammingNorm v := by
  unfold hammingNorm
  exact Finset.card_equiv σ (by simp)

/-- `GL(k, F₂)` acts transitively on the nonzero vectors of `F₂^k` (used in the proof of
arXiv:2601.20927, Lemma `prop:uniform_weight_distribution`: any two nontrivial logical `X`
operators are related by a `CNOT` circuit). -/
theorem exists_det_ne_zero_vecMul_eq {lam : Type*} [Fintype lam] [DecidableEq lam]
    {a a' : lam → F2} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∃ M : Matrix lam lam F2, M.det ≠ 0 ∧ a ᵥ* M = a' := by
  have := MulAction.isPretransitive_of_is_two_pretransitive
    (G := (lam → ZMod 2) ≃ₗ[ZMod 2] (lam → ZMod 2)) (α := Projectivization (ZMod 2) (lam → ZMod 2))
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq ((lam → ZMod 2) ≃ₗ[ZMod 2] (lam → ZMod 2))
    (Projectivization.mk (ZMod 2) a ha) (Projectivization.mk (ZMod 2) a' ha')
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at hg
  obtain ⟨c, hc⟩ := hg
  have hc1 : c = 1 := Subsingleton.elim _ _
  subst hc1
  rw [one_smul] at hc
  refine ⟨(LinearMap.toMatrix' g.toLinearMap)ᵀ, ?_, ?_⟩
  · rw [det_transpose]
    have h := congrArg det (show LinearMap.toMatrix' g.toLinearMap *
        LinearMap.toMatrix' g.symm.toLinearMap = 1 by
      rw [← LinearMap.toMatrix'_comp]; simp)
    rw [det_mul, det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  · rw [vecMul_transpose, LinearMap.toMatrix'_mulVec]
    exact hc.symm

/-! ### Logical classes and their weight distribution -/

variable (C : CSSCode ι)

open Classical in
/-- The `X`-type physical operators of weight `w` implementing the logical `X` class of `u`:
the words `v ∈ u + C_X` with `|v| = w` (arXiv:2601.20927, Def. *Logical Pauli equivalence
classes*, `𝒫_{P̄, w}`, for `X`-type `P̄` in a CSS logical basis). -/
noncomputable def xClassWeight (u : ι → F2) (w : ℕ) : Finset (ι → F2) :=
  univ.filter fun v => v - u ∈ C.C_X ∧ hammingNorm v = w

theorem mem_xClassWeight {u : ι → F2} {w : ℕ} {v : ι → F2} :
    v ∈ C.xClassWeight u w ↔ v - u ∈ C.C_X ∧ hammingNorm v = w := by
  classical
  simp [xClassWeight]

variable {C}

namespace LogicalBasis

variable {lam : Type*} [Fintype lam] (B : LogicalBasis C lam)

/-- The logical coordinates `a_l = z_l ⬝ v` of a word. -/
def coords (v : ι → F2) : lam → F2 := fun l => B.lz l ⬝ᵥ v

omit [DecidableEq ι] in
/-- A word of `C_Z^⊥` is its logical word modulo `X`-stabilizers. -/
theorem sub_word_coords_mem {v : ι → F2} (hv : v ∈ C.C_Z.dual) :
    v - B.word (B.coords v) ∈ C.C_X := by
  classical
  refine C.mem_C_X_of_pairing B.lx B.lz B.lx_mem B.lz_mem B.lz_dotProduct_lx B.card_eq
    (Submodule.sub_mem _ hv (B.word_mem _)) fun l => ?_
  rw [dotProduct_sub, B.dotProduct_word, coords, sub_self]

omit [DecidableEq ι] in
/-- `X`-stabilizers have zero logical coordinates. -/
theorem coords_eq_zero_of_mem {s : ι → F2} (hs : s ∈ C.C_X) : B.coords s = 0 := by
  funext l
  change B.lz l ⬝ᵥ s = 0
  rw [dotProduct_comm]
  exact LinearCode.mem_dual.1 (B.lz_mem l) s hs

omit [DecidableEq ι] in
/-- The logical coordinates are additive. -/
theorem coords_sub (v v' : ι → F2) : B.coords (v - v') = B.coords v - B.coords v' := by
  funext l
  simp [coords, dotProduct_sub]

omit [DecidableEq ι] in
/-- A word of `C_Z^⊥` is an `X`-stabilizer iff its logical coordinates vanish. -/
theorem mem_C_X_iff_coords_eq_zero {v : ι → F2} (hv : v ∈ C.C_Z.dual) :
    v ∈ C.C_X ↔ B.coords v = 0 := by
  refine ⟨B.coords_eq_zero_of_mem, fun h => ?_⟩
  have := B.sub_word_coords_mem hv
  rwa [h, word, Finset.sum_eq_zero (fun j _ => by simp), sub_zero] at this

omit [DecidableEq ι] in
/-- The logical coordinates of a word. -/
theorem coords_word (a : lam → F2) : B.coords (B.word a) = a :=
  funext fun l => B.dotProduct_word l a

omit [DecidableEq ι] in
/-- Two words of `C_Z^⊥` are in the same `X` class iff their logical coordinates agree. -/
theorem sub_mem_C_X_iff {v v' : ι → F2} (hv : v ∈ C.C_Z.dual) (hv' : v' ∈ C.C_Z.dual) :
    v - v' ∈ C.C_X ↔ B.coords v = B.coords v' := by
  rw [B.mem_C_X_iff_coords_eq_zero (Submodule.sub_mem _ hv hv'), coords_sub, sub_eq_zero]

variable [DecidableEq lam] in
/-- **One direction of the uniform weight distribution** (arXiv:2601.20927, proof of
Lemma `prop:uniform_weight_distribution`): in a phantom basis the class of `u` has at most as
many weight-`w` representatives as the class of `u'`, for nontrivial `u, u'`. -/
theorem PhantomIn.card_xClassWeight_le (hB : B.PhantomIn) {u u' : ι → F2}
    (hu : u ∈ C.C_Z.dual) (hu0 : u ∉ C.C_X) (hu' : u' ∈ C.C_Z.dual) (hu'0 : u' ∉ C.C_X)
    (w : ℕ) : #(C.xClassWeight u w) ≤ #(C.xClassWeight u' w) := by
  have ha : B.coords u ≠ 0 := fun h => hu0 ((B.mem_C_X_iff_coords_eq_zero hu).2 h)
  have ha' : B.coords u' ≠ 0 := fun h => hu'0 ((B.mem_C_X_iff_coords_eq_zero hu').2 h)
  obtain ⟨M, hM, hMa⟩ := exists_det_ne_zero_vecMul_eq ha ha'
  obtain ⟨σ, hσ, hσM⟩ := B.phantomIn_iff.1 hB M hM
  have hw := B.word_comp_sub_mem hσ (B.coords u)
  rw [hσM, hMa] at hw
  have h1 : (u - B.word (B.coords u)) ∘ σ ∈ C.C_X := (hσ.1 _).2 (B.sub_word_coords_mem hu)
  have h3 := B.sub_word_coords_mem hu'
  have key : u ∘ σ - u' ∈ C.C_X := by
    have : u ∘ σ - u' = (u - B.word (B.coords u)) ∘ σ +
        (B.word (B.coords u) ∘ σ - B.word (B.coords u')) - (u' - B.word (B.coords u')) := by
      funext i
      simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
      abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.add_mem _ h1 hw) h3
  refine Finset.card_le_card_of_injOn (fun v => v ∘ σ) (fun v hv => ?_) ?_
  · rw [Finset.mem_coe, mem_xClassWeight] at hv ⊢
    refine ⟨?_, by rw [hammingNorm_comp_perm, hv.2]⟩
    have : v ∘ σ - u' = (v - u) ∘ σ + (u ∘ σ - u') := by
      funext i
      simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
      abel
    rw [this]
    exact Submodule.add_mem _ ((hσ.1 _).2 hv.1) key
  · intro v _ v' _ h
    exact (Equiv.surjective σ).injective_comp_right h

end LogicalBasis

/-- **Uniform weight distribution of logical operators on phantom codes** (arXiv:2601.20927,
Lemma `prop:uniform_weight_distribution`, `X` sector): for every weight `w`, all nontrivial
logical `X` classes of a CSS phantom code have the same number of weight-`w` representatives. -/
theorem IsPhantom.card_xClassWeight_eq (h : C.IsPhantom) {u u' : ι → F2}
    (hu : u ∈ C.C_Z.dual) (hu0 : u ∉ C.C_X) (hu' : u' ∈ C.C_Z.dual) (hu'0 : u' ∉ C.C_X)
    (w : ℕ) : #(C.xClassWeight u w) = #(C.xClassWeight u' w) := by
  obtain ⟨k, B, hB⟩ := h
  exact le_antisymm (hB.card_xClassWeight_le B hu hu0 hu' hu'0 w)
    (hB.card_xClassWeight_le B hu' hu'0 hu hu0 w)

open Classical in
/-- The weight-`d` words of `C_Z^⊥ \ C_X`: the weight-`d` physical `X` operators implementing a
nontrivial logical `X` operator. -/
noncomputable def nontrivialWeight (d : ℕ) : Finset (ι → F2) :=
  univ.filter fun v => v ∈ C.C_Z.dual ∧ v ∉ C.C_X ∧ hammingNorm v = d

theorem mem_nontrivialWeight {d : ℕ} {v : ι → F2} :
    v ∈ C.nontrivialWeight d ↔ v ∈ C.C_Z.dual ∧ v ∉ C.C_X ∧ hammingNorm v = d := by
  classical
  simp [nontrivialWeight]

/-- **The number of weight-`d` nontrivial logical `X` operators of a phantom code** is
`η (2^k - 1)`, with `η` the number of weight-`d` representatives of any one nontrivial class
(arXiv:2601.20927, proof of Thm. `thm:phantom_css_hamming_bound`: "the left-hand side `η(2^k-1)`
counts the total number of weight-`d` Pauli-`X` physical operators that implement nontrivial
logical `X`-type operators"). -/
theorem IsPhantom.card_nontrivialWeight_eq (h : C.IsPhantom) {u₀ : ι → F2}
    (hu₀ : u₀ ∈ C.C_Z.dual) (hu₀0 : u₀ ∉ C.C_X) (d : ℕ) :
    #(C.nontrivialWeight d) =
      #(C.xClassWeight u₀ d) * (2 ^ C.toStabCode.numLogical - 1) := by
  classical
  obtain ⟨k, B, hB⟩ := id h
  let A : Finset (Fin k → F2) := univ.filter (· ≠ 0)
  have hmaps : ∀ v ∈ C.nontrivialWeight d, B.coords v ∈ A := fun v hv => by
    rw [mem_nontrivialWeight] at hv
    simpa [A] using mt (B.mem_C_X_iff_coords_eq_zero hv.1).2 hv.2.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ a ∈ A, #((C.nontrivialWeight d).filter fun v => B.coords v = a) =
      #(C.xClassWeight u₀ d) := fun a ha => by
    have ha0 : a ≠ 0 := by simpa [A] using ha
    have hwa : B.word a ∉ C.C_X := fun hm => ha0 <| by
      rw [← B.coords_word a]; exact B.coords_eq_zero_of_mem hm
    rw [h.card_xClassWeight_eq hu₀ hu₀0 (B.word_mem a) hwa d]
    congr 1
    ext v
    rw [mem_filter, mem_nontrivialWeight, mem_xClassWeight]
    constructor
    · rintro ⟨⟨hv, -, hw⟩, rfl⟩
      refine ⟨?_, hw⟩
      rw [B.sub_mem_C_X_iff hv (B.word_mem _), B.coords_word]
    · rintro ⟨hva, hw⟩
      have hv : v ∈ C.C_Z.dual := by
        have := Submodule.add_mem _ (C.orth hva) (B.word_mem a)
        rwa [sub_add_cancel] at this
      have hc : B.coords v = a := by
        rw [← B.coords_word a]; exact (B.sub_mem_C_X_iff hv (B.word_mem a)).1 hva
      refine ⟨⟨hv, fun hm => ha0 ?_, hw⟩, hc⟩
      rw [← hc]; exact B.coords_eq_zero_of_mem hm
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hA : #A = Fintype.card (Fin k → F2) - 1 := by
    simp only [A, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  rw [hA, Fintype.card_fun, ZMod.card, B.card_eq]

/-- **Hamming-type bound with binomial right-hand side** (arXiv:2601.20927,
Thm. `thm:phantom_css_hamming_bound` with `B(n, d) ≤ C(n, d)`): `η (2^k - 1) ≤ C(n, d)`. -/
theorem IsPhantom.mul_le_choose (h : C.IsPhantom) {u₀ : ι → F2}
    (hu₀ : u₀ ∈ C.C_Z.dual) (hu₀0 : u₀ ∉ C.C_X) (d : ℕ) :
    #(C.xClassWeight u₀ d) * (2 ^ C.toStabCode.numLogical - 1) ≤
      (Fintype.card ι).choose d := by
  classical
  rw [← h.card_nontrivialWeight_eq hu₀ hu₀0 d]
  have hc := card_hammingNorm_eq (ι := ι) (α := F2) d
  simp only [ZMod.card, show 2 - 1 = 1 from rfl, one_pow, one_mul] at hc
  rw [← hc]
  refine Finset.card_le_card fun v hv => ?_
  rw [mem_nontrivialWeight] at hv
  simpa using hv.2.2

/-! ### The packing number `B(n, d)` -/

variable (ι) in
open Classical in
/-- `B(n, d)` (arXiv:2601.20927, Thm. `thm:phantom_css_hamming_bound`): the maximal number of
weight-`d` binary words on `ι` any two distinct of which sum to a word of weight at least `d`. -/
noncomputable def packingNumber (d : ℕ) : ℕ :=
  ((univ : Finset (Finset (ι → F2))).filter fun S =>
    (∀ v ∈ S, hammingNorm v = d) ∧
      ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → d ≤ hammingNorm (v + v')).sup Finset.card

/-- Every admissible family has at most `B(n, d)` members. -/
theorem card_le_packingNumber {d : ℕ} (S : Finset (ι → F2)) (hS : ∀ v ∈ S, hammingNorm v = d)
    (hS' : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → d ≤ hammingNorm (v + v')) :
    #S ≤ packingNumber ι d := by
  classical
  unfold packingNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS, hS'⟩)

/-- `B(n, d) ≤ C(n, d)` (arXiv:2601.20927, Thm. `thm:phantom_css_hamming_bound`). -/
theorem packingNumber_le_choose (d : ℕ) : packingNumber ι d ≤ (Fintype.card ι).choose d := by
  classical
  unfold packingNumber
  refine Finset.sup_le fun S hS => ?_
  rw [Finset.mem_filter] at hS
  have hc := card_hammingNorm_eq (ι := ι) (α := F2) d
  simp only [ZMod.card, show 2 - 1 = 1 from rfl, one_pow, one_mul] at hc
  rw [← hc]
  exact Finset.card_le_card fun v hv => by simpa using hS.2.1 v hv

/-- **The Hamming bound for CSS phantom codes** (arXiv:2601.20927,
Thm. `thm:phantom_css_hamming_bound`, sector `X`): `η (2^k - 1) ≤ B(n, d)`.

**Local fix (sector nondegeneracy):** the source's proof needs the sum of two distinct
weight-`d` representatives to have weight at least `d`; for two representatives of the same
class the sum is a nonzero stabilizer. The hypothesis `hd` asks that every nonzero word of
`C_Z^⊥`, stabilizers included, has weight at least `d` (for `d = d_X` this says that no nonzero
`X` stabilizer is lighter than `d_X`). See `docs/paper-gaps/koh26_phantom_codes_scope.tex`. -/
theorem IsPhantom.mul_le_packingNumber (h : C.IsPhantom) {u₀ : ι → F2}
    (hu₀ : u₀ ∈ C.C_Z.dual) (hu₀0 : u₀ ∉ C.C_X) {d : ℕ}
    (hd : ∀ v ∈ C.C_Z.dual, v ≠ 0 → d ≤ hammingNorm v) :
    #(C.xClassWeight u₀ d) * (2 ^ C.toStabCode.numLogical - 1) ≤ packingNumber ι d := by
  rw [← h.card_nontrivialWeight_eq hu₀ hu₀0 d]
  refine card_le_packingNumber _ (fun v hv => ((mem_nontrivialWeight).1 hv).2.2)
    fun v hv v' hv' hne => ?_
  rw [mem_nontrivialWeight] at hv hv'
  refine hd _ (Submodule.add_mem _ hv.1 hv'.1) fun h0 => hne ?_
  rw [← sub_eq_zero, sub_eq_add_neg, ZModModule.neg_eq_self]
  exact h0

/-- **Hamming bound with one representative per class** (arXiv:2601.20927,
Thm. `thm:phantom_css_hamming_bound` with `η = 1`, no nondegeneracy hypothesis): if every
nontrivial logical `X` class has a weight-`d` representative (`η ≥ 1`) and every nontrivial
logical `X` operator has weight at least `d` (`d ≤ d_X`), then `2^k - 1 ≤ B(n, d)`. -/
theorem IsPhantom.two_pow_sub_one_le_packingNumber (h : C.IsPhantom) {u₀ : ι → F2}
    (hu₀ : u₀ ∈ C.C_Z.dual) (hu₀0 : u₀ ∉ C.C_X) {d : ℕ}
    (hη : (C.xClassWeight u₀ d).Nonempty)
    (hd : ∀ v ∈ C.C_Z.dual, v ∉ C.C_X → d ≤ hammingNorm v) :
    2 ^ C.toStabCode.numLogical - 1 ≤ packingNumber ι d := by
  classical
  obtain ⟨k, B, hB⟩ := id h
  have hne : ∀ a : Fin k → F2, a ≠ 0 → (C.xClassWeight (B.word a) d).Nonempty := fun a ha => by
    have hwa : B.word a ∉ C.C_X := fun hm => ha <| by
      rw [← B.coords_word a]; exact B.coords_eq_zero_of_mem hm
    rw [← Finset.card_pos, ← h.card_xClassWeight_eq hu₀ hu₀0 (B.word_mem a) hwa d]
    exact Finset.card_pos.2 hη
  let rep : (Fin k → F2) → (ι → F2) := fun a =>
    if ha : a ≠ 0 then (hne a ha).choose else 0
  have hrep : ∀ a, a ≠ 0 → rep a ∈ C.xClassWeight (B.word a) d := fun a ha => by
    simp only [rep, ne_eq, ha, not_false_eq_true, ↓reduceDIte]
    exact (hne a ha).choose_spec
  have hrepZ : ∀ a, a ≠ 0 → rep a ∈ C.C_Z.dual := fun a ha => by
    have := Submodule.add_mem _ (C.orth ((C.mem_xClassWeight.1 (hrep a ha)).1)) (B.word_mem a)
    rwa [sub_add_cancel] at this
  have hcoords : ∀ a, a ≠ 0 → B.coords (rep a) = a := fun a ha =>
    ((B.sub_mem_C_X_iff (hrepZ a ha) (B.word_mem a)).1
      ((C.mem_xClassWeight.1 (hrep a ha)).1)).trans (B.coords_word a)
  let A : Finset (Fin k → F2) := univ.filter (· ≠ 0)
  have hA : #A = 2 ^ C.toStabCode.numLogical - 1 := by
    simp only [A, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    rw [Fintype.card_fun, ZMod.card, B.card_eq]
  have hinj : Set.InjOn rep A := fun a ha a' ha' heq => by
    have ha0 : a ≠ 0 := by simpa [A] using ha
    have ha0' : a' ≠ 0 := by simpa [A] using ha'
    rw [← hcoords a ha0, ← hcoords a' ha0', heq]
  rw [← hA, ← Finset.card_image_of_injOn hinj]
  refine card_le_packingNumber _ (fun v hv => ?_) fun v hv v' hv' hvv => ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact (C.mem_xClassWeight.1 (hrep a (by simpa [A] using ha))).2
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hv'
    have ha0 : a ≠ 0 := by simpa [A] using ha
    have ha0' : a' ≠ 0 := by simpa [A] using ha'
    have hsum : rep a + rep a' = rep a - rep a' := by
      rw [sub_eq_add_neg, ZModModule.neg_eq_self]
    rw [hsum]
    refine hd _ (Submodule.sub_mem _ (hrepZ a ha0) (hrepZ a' ha0')) fun hm => hvv ?_
    have := (B.sub_mem_C_X_iff (hrepZ a ha0) (hrepZ a' ha0')).1 hm
    rw [hcoords a ha0, hcoords a' ha0'] at this
    rw [this]

end CSSCode
