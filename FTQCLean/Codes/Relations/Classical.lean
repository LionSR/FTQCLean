/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedSolomon
import FTQCLean.Classical.Singleton
import FTQCLean.Codes.Classical.Small
import FTQCLean.Codes.Classical.Hamming743
import FTQCLean.Codes.Quantum.ReedMuller
import FTQCLean.Codes.Quantum.BinaryHamming

/-!
# Relations between classical codes recorded in the Error Correction Zoo

Identities between the classical code definitions of the library that the Error Correction Zoo
records as relations between its entries. A code is compared with another one on other
coordinates through `LinearCode.restrict` along a bijection of the coordinates.

Zoo entries related here (ids of <https://errorcorrectionzoo.org/c/ID>): `repetition`,
`q-ary_repetition`, `reed_solomon`, `reed_muller`, `parity_check`, `spc_4_3_2`, `hamming`,
`hamming743`, `hamming844`, `simplex`.

## Main statements

* `CodeRelations.reedSolomon_one_eq_repetitionCode`: Reed-Solomon codes of dimension one are
  repetition codes.
* `CodeRelations.repetition3_eq_repetitionCode`: the `[3, 1, 3]` code is the binary
  repetition code of length three.
* `CodeRelations.reedMuller_zero_eq_repetitionCode`: `R(0, m)` is the repetition code.
* `CodeRelations.reedMuller_eq_dual_repetitionCode`: `R(m, m + 1)` is the single parity-check
  code; `CodeRelations.reedMuller12_eq_dual_repetitionCode` and
  `CodeRelations.reedMuller23_eq_dual_repetitionCode` for the `[4, 3, 2]` and `[8, 7, 2]` codes.
* `CodeRelations.binaryHammingCode_eq_puncturedReedMuller`: the binary Hamming code with
  `s + 2` checks is the punctured Reed-Muller code `R*(s, s + 2)`;
  `CodeRelations.binaryHammingCode_two_eq_repetitionCode` for `s = 0`.
* `CodeRelations.simplex_eq_puncturedReedMullerEven_one`: the simplex code is the punctured
  first-order Reed-Muller code without constants.
* `CodeRelations.hamming743_eq_restrict_binaryHammingCode`: the `[7, 4, 3]` code is the binary
  Hamming code with three checks, relabelled.
* `CodeRelations.hamming743_eq_restrict_extendedHamming844`: puncturing the `[8, 4, 4]`
  extended Hamming code at one coordinate gives the `[7, 4, 3]` code.
-/

open Module

namespace CodeRelations

variable {K ι κ : Type*} [Field K]

/-! ### Relabelling coordinates -/

/-- Membership in a code read along a bijection of the coordinates. -/
theorem mem_restrict_equiv {C : LinearCode K ι} (e : κ ≃ ι) {y : κ → K} :
    y ∈ LinearCode.restrict e C ↔ y ∘ e.symm ∈ C := by
  rw [LinearCode.mem_restrict]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Function.comp_assoc] using hx
  · intro h
    exact ⟨y ∘ e.symm, h, by simp [Function.comp_assoc]⟩

/-- Reading a code along two maps in turn is reading it along their composite. -/
theorem restrict_restrict {ι' : Type*} (f : ι' → κ) (g : κ → ι) (C : LinearCode K ι) :
    LinearCode.restrict f (LinearCode.restrict g C) = LinearCode.restrict (g ∘ f) C := by
  ext y
  simp only [LinearCode.mem_restrict]
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z ∘ g, ⟨z, hz, rfl⟩, rfl⟩

/-- The comap along `funCongrLeft e` (the relabelling used by `CSSCode.reindex`) is the reading
of the code along `e.symm`. -/
theorem comap_funCongrLeft_eq_restrict (e : ι ≃ κ) (D : LinearCode K ι) :
    D.comap (LinearEquiv.funCongrLeft K K e).toLinearMap = LinearCode.restrict e.symm D := by
  ext y
  rw [mem_restrict_equiv, Equiv.symm_symm]
  rfl

variable [Fintype ι] [Fintype κ]

/-- Relabelling the coordinates commutes with taking the dual. -/
theorem dual_restrict_equiv (e : κ ≃ ι) (C : LinearCode K ι) :
    (LinearCode.restrict e C).dual = LinearCode.restrict e C.dual := by
  ext y
  rw [mem_restrict_equiv, LinearCode.mem_dual, LinearCode.mem_dual]
  constructor
  · intro h x hx
    have h1 := h (x ∘ e) ((mem_restrict_equiv e).2 (by simpa [Function.comp_assoc] using hx))
    rwa [← Matrix.comp_equiv_symm_dotProduct, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id] at h1
  · intro h x hx
    have h1 := h _ ((mem_restrict_equiv e).1 hx)
    rwa [Matrix.comp_equiv_symm_dotProduct] at h1

omit [Fintype ι] [Fintype κ] in
/-- The repetition code read along any map is the repetition code. -/
theorem restrict_repetitionCode (f : κ → ι) :
    LinearCode.restrict f (LinearCode.repetitionCode K ι) = LinearCode.repetitionCode K κ := by
  rw [LinearCode.restrict, LinearCode.repetitionCode, LinearCode.repetitionCode,
    Submodule.map_span, Set.image_singleton]
  rfl

/-! ### Repetition codes -/

omit [Fintype ι] [Fintype κ] in
/-- **Repetition codes are Reed-Solomon codes.** The Reed-Solomon code of dimension one at any
evaluation points is the repetition code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/q-ary_repetition> ⊂
<https://errorcorrectionzoo.org/c/reed_solomon> -/
theorem reedSolomon_one_eq_repetitionCode (α : ι → K) :
    LinearCode.reedSolomon α 1 = LinearCode.repetitionCode K ι := by
  ext x
  rw [LinearCode.mem_reedSolomon, LinearCode.mem_repetitionCode]
  constructor
  · rintro ⟨f, hf, hx⟩
    refine ⟨f.coeff 0, funext fun i => ?_⟩
    rw [← hx i, Polynomial.eq_C_of_degree_lt_one hf]
    simp
  · rintro ⟨a, rfl⟩
    exact ⟨Polynomial.C a, (Polynomial.degree_C_le).trans_lt (by norm_num), fun i => by simp⟩

/-- **The `[3, 1, 3]` code is the binary repetition code.**

Error Correction Zoo: <https://errorcorrectionzoo.org/c/repetition> ⊂
<https://errorcorrectionzoo.org/c/q-ary_repetition> -/
theorem repetition3_eq_repetitionCode :
    Repetition3.code = LinearCode.repetitionCode (ZMod 2) (Fin 3) := by
  rw [← Repetition3.ofGenerator_generatorMatrix, LinearCode.ofGenerator,
    LinearCode.repetitionCode, Set.range_unique]
  congr 2
  funext j
  fin_cases j <;> rfl

/-- **`R(0, m)` is the repetition code** of length `2 ^ m`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/repetition> ⊂
<https://errorcorrectionzoo.org/c/reed_muller> -/
theorem reedMuller_zero_eq_repetitionCode (m : ℕ) :
    reedMuller 0 m = LinearCode.repetitionCode (ZMod 2) (Fin m → ZMod 2) := by
  rw [reedMuller, LinearCode.repetitionCode]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_setOf_eq, nonpos_iff_eq_zero, Finset.card_eq_zero,
    exists_eq_left, reedMullerMonomial_empty, Set.mem_singleton_iff]
  exact eq_comm

/-! ### Single parity-check codes -/

/-- **`R(m, m + 1)` is the single parity-check code**: the dual of the repetition code of
length `2 ^ (m + 1)`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/parity_check> ~
<https://errorcorrectionzoo.org/c/reed_muller> -/
theorem reedMuller_eq_dual_repetitionCode (m : ℕ) :
    reedMuller m (m + 1) = (LinearCode.repetitionCode (ZMod 2) (Fin (m + 1) → ZMod 2)).dual := by
  have h := dual_reedMuller 0 m
  rw [zero_add] at h
  rw [← h, reedMuller_zero_eq_repetitionCode]

/-- **The `[4, 3, 2]` code is the single parity-check code of length four**, the dual of the
repetition code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/spc_4_3_2> ⊂
<https://errorcorrectionzoo.org/c/parity_check> -/
theorem reedMuller12_eq_dual_repetitionCode :
    ReedMuller12.code = (LinearCode.repetitionCode (ZMod 2) (Fin 4)).dual := by
  rw [← ReedMuller12.restrict_reedMuller, reedMuller_eq_dual_repetitionCode,
    dual_restrict_equiv, restrict_repetitionCode]

/-- **The `[8, 7, 2]` code is the single parity-check code of length eight**, the dual of the
repetition code. With `reedMuller12_eq_dual_repetitionCode`, the `[4, 3, 2]` and `[8, 7, 2]`
codes are the members of length four and eight of the single parity-check family.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/spc_4_3_2> ⊂
<https://errorcorrectionzoo.org/c/parity_check>, and
<https://errorcorrectionzoo.org/c/parity_check> ~ <https://errorcorrectionzoo.org/c/repetition>
-/
theorem reedMuller23_eq_dual_repetitionCode :
    ReedMuller23.code = (LinearCode.repetitionCode (ZMod 2) (Fin 8)).dual := by
  rw [← ReedMuller23.restrict_reedMuller, reedMuller_eq_dual_repetitionCode,
    dual_restrict_equiv, restrict_repetitionCode]

/-! ### Hamming, simplex and punctured Reed-Muller codes -/

/-- **Hamming codes are punctured Reed-Muller codes**: the binary Hamming code with `s + 2`
checks is `R*(s, s + 2)`, the Reed-Muller code `R(s, s + 2)` with the coordinate `0` deleted.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming> ~
<https://errorcorrectionzoo.org/c/reed_muller> -/
theorem binaryHammingCode_eq_puncturedReedMuller (s : ℕ) :
    binaryHammingCode (Fin (s + 2)) = puncturedReedMuller s (s + 2) := by
  have h := dual_puncturedReedMullerEven 1 s
  rw [show 1 + s + 1 = s + 2 by omega, puncturedReedMullerEven_one_eq_dual_binaryHammingCode,
    LinearCode.dual_dual] at h
  exact h

/-- **The smallest Hamming code is the repetition code**: the binary Hamming code with two
checks is the repetition code of length three.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming> ~
<https://errorcorrectionzoo.org/c/repetition> -/
theorem binaryHammingCode_two_eq_repetitionCode :
    binaryHammingCode (Fin 2) =
      LinearCode.repetitionCode (ZMod 2) {v : Fin 2 → ZMod 2 // v ≠ 0} := by
  rw [binaryHammingCode_eq_puncturedReedMuller 0, puncturedReedMuller,
    reedMuller_zero_eq_repetitionCode, restrict_repetitionCode]

/-- **Simplex codes are punctured first-order Reed-Muller codes**: the simplex code with `r`
rows is the span of the punctured monomials of degree one, `R*(1, r)` without the all-ones word.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/reed_muller> ~
<https://errorcorrectionzoo.org/c/simplex> -/
theorem simplex_eq_puncturedReedMullerEven_one (r : ℕ) :
    BinaryHamming.simplex r = puncturedReedMullerEven 1 r := by
  rw [puncturedReedMullerEven_one_eq_dual_binaryHammingCode, ← BinaryHamming.dual_simplex,
    LinearCode.dual_dual]

/-- **The `[7, 4, 3]` code is the binary Hamming code with three checks**, with the coordinates
numbered along the columns of its parity-check matrix (`BinaryHamming.steaneEquiv`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming743> ⊂
<https://errorcorrectionzoo.org/c/hamming> -/
theorem hamming743_eq_restrict_binaryHammingCode :
    Hamming743.code =
      LinearCode.restrict BinaryHamming.steaneEquiv (binaryHammingCode (Fin 3)) := by
  have h := congrArg CSSCode.C_X BinaryHamming.reindex_css_three
  have hd : Hamming743.code.dual =
      LinearCode.restrict BinaryHamming.steaneEquiv (BinaryHamming.simplex 3) := by
    rw [← comap_funCongrLeft_eq_restrict, Equiv.symm_symm] at *
    exact h.symm
  rw [← LinearCode.dual_dual Hamming743.code, hd, dual_restrict_equiv,
    BinaryHamming.dual_simplex]

/-- **Puncturing the `[8, 4, 4]` extended Hamming code gives the `[7, 4, 3]` code.** Deleting
the coordinate `0` (the point `0` of `R(1, 3)`) of `ExtendedHamming844.code` and numbering the
seven remaining coordinates along the columns of the parity-check matrix of the `[7, 4, 3]` code
gives `Hamming743.code`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming743> ~
<https://errorcorrectionzoo.org/c/hamming844> -/
theorem hamming743_eq_restrict_extendedHamming844 :
    Hamming743.code = LinearCode.restrict
      (fun j => (ReedMuller.bookPoint 3).symm (BinaryHamming.steaneEquiv j).1)
      ExtendedHamming844.code := by
  rw [← ExtendedHamming844.restrict_reedMuller, restrict_restrict,
    hamming743_eq_restrict_binaryHammingCode, binaryHammingCode_eq_puncturedReedMuller 1,
    puncturedReedMuller, restrict_restrict]
  congr 1
  funext j
  simp

end CodeRelations
