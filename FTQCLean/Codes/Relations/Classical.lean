/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Algebraic.ReedSolomon
import FTQCLean.Classical.Bounds.Singleton
import FTQCLean.Codes.Classical.Small
import FTQCLean.Codes.Classical.Hamming743
import FTQCLean.Codes.Quantum.Transversal.ReedMuller

/-!
# Relations between classical codes recorded in the Error Correction Zoo

Identities between the classical code definitions of the library that the Error Correction Zoo
records as relations between its entries. A code is compared with another one on other
coordinates through `LinearCode.restrict` along a bijection of the coordinates. Shortening a
code `D` on the points of `F₂^m` at the point `0` is written
`LinearCode.restrict Subtype.val (D ⊓ ker (proj 0))`: the words of `D` vanishing at `0`, read on
the nonzero points.

Zoo entries related here (ids of <https://errorcorrectionzoo.org/c/ID>): `repetition`,
`q-ary_repetition`, `reed_solomon`, `reed_muller`, `parity_check`, `spc_4_3_2`,
`hamming`.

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
* `CodeRelations.puncturedReedMullerEven_eq_shortened`: the punctured Reed-Muller code without
  constants is `R(r, m)` shortened at the point `0`.

The relations involving the simplex code and the `[7, 4, 3]` code are in
`FTQCLean.Codes.Relations.Hamming`.
-/

open Matrix Module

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
    rw [dotProduct_comm, comp_equiv_symm_dotProduct, dotProduct_comm]
    exact h1
  · intro h x hx
    have h1 := h _ ((mem_restrict_equiv e).1 hx)
    rw [comp_equiv_symm_dotProduct] at h1
    simpa [Function.comp_assoc] using h1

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
    reedSolomon α 1 = LinearCode.repetitionCode K ι := by
  ext x
  rw [mem_reedSolomon, LinearCode.mem_repetitionCode]
  constructor
  · rintro ⟨f, hf, hx⟩
    refine ⟨f.coeff 0, funext fun i => ?_⟩
    rw [← hx i, Polynomial.eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 hf)]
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
  simp only [Set.mem_image, Set.mem_ofPred_eq, nonpos_iff_eq_zero, Finset.card_eq_zero,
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
    ← dual_restrict_equiv, restrict_repetitionCode]
  rfl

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
    ← dual_restrict_equiv, restrict_repetitionCode]
  rfl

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

/-! ### Shortening Reed-Muller codes at the point `0` -/

/-- The words of `D` that vanish at the point `0`, read on the nonzero points: the shortening
of a code on the points of `F₂^m` at `0`. -/
theorem mem_shortened {m : ℕ} {D : LinearCode (ZMod 2) (Fin m → ZMod 2)}
    {y : {x : Fin m → ZMod 2 // x ≠ 0} → ZMod 2} :
    y ∈ LinearCode.restrict Subtype.val (D ⊓ LinearMap.ker (LinearMap.proj 0)) ↔
      ∃ x ∈ D, x 0 = 0 ∧ x ∘ Subtype.val = y := by
  simp [LinearCode.mem_restrict, and_assoc]

/-- **Shortened Reed-Muller codes**: the punctured Reed-Muller code without constants,
`puncturedReedMullerEven r m`, is `R(r, m)` shortened at the point `0`. -/
theorem puncturedReedMullerEven_eq_shortened (r m : ℕ) :
    puncturedReedMullerEven r m = LinearCode.restrict Subtype.val
      (reedMuller r m ⊓ LinearMap.ker (LinearMap.proj 0)) := by
  apply le_antisymm
  · rw [puncturedReedMullerEven, Submodule.span_le]
    rintro _ ⟨S, ⟨h1, hr⟩, rfl⟩
    refine mem_shortened.2 ⟨reedMullerMonomial S, reedMullerMonomial_mem_reedMuller hr, ?_, rfl⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.1 h1
    rw [reedMullerMonomial_apply]
    exact Finset.prod_eq_zero hi rfl
  · intro y hy
    obtain ⟨x, hx, hx0, rfl⟩ := mem_shortened.1 hy
    have key : ∀ z ∈ reedMuller r m,
        (z - z 0 • (1 : (Fin m → ZMod 2) → ZMod 2)) ∘ Subtype.val ∈
          puncturedReedMullerEven r m := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨S, hS, rfl⟩ := hz
        rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
        · simp [reedMullerMonomial_empty]
        · have h0 : reedMullerMonomial S 0 = 0 := by
            rw [reedMullerMonomial_apply]
            exact Finset.prod_eq_zero hi rfl
          rw [h0, zero_smul, sub_zero]
          exact puncturedMonomial_mem_puncturedReedMullerEven
            (Finset.card_pos.2 ⟨i, hi⟩) hS
      | zero => simp
      | add a b _ _ ha hb =>
        have h := (puncturedReedMullerEven r m).add_mem ha hb
        convert h using 1
        funext p
        simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.one_apply, mul_one]
        ring
      | smul c a _ ha =>
        have h := (puncturedReedMullerEven r m).smul_mem c ha
        convert h using 1
        funext p
        simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
          mul_one]
        ring
    simpa [hx0] using key x hx

end CodeRelations
