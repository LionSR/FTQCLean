/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Overlap.ProductOverlap
import FTQCLean.Quantum.Code.Conditions
import FTQCLean.Binary.F2

/-!
# Codes attaining the sharp product-overlap bound

Bravyi, Lee, Li and Yoshida (arXiv:2405.01332, Eqs. (27)–(28))
pair a biased superposition of the two constant words with the uniform
superposition of words of weight two to encode one qubit. Here the
weight-two words are separated into edge-disjoint perfect matchings.
Each matching gives one mutually orthogonal logical word with the same
one-site marginals. The round-robin factorization gives code dimension
`n` for every even length `n ≥ 4`, preserving overlap `1 − 2/n` with
the all-zero input. The converse is `QCode.DistGE.basisOverlap_le`.
-/

open Finset Matrix Module

namespace QCode

/-- Edge-disjoint perfect matchings of the site set. The colors need not
cover all pairs. -/
structure MatchingFamily (ι β : Type*) where
  mate : β → ι → ι
  swap : ∀ a, Function.Involutive (mate a)
  ne : ∀ a i, mate a i ≠ i
  distinct : ∀ i, Function.Injective (fun a => mate a i)

namespace MatchingFamily

variable {ι β : Type*} (M : MatchingFamily ι β)

private def roundRobin {R : Type*} [AddCommGroup R] [DecidableEq R]
    (hd : Function.Injective (fun a : R => a + a)) : MatchingFamily (Option R) R where
  mate a i := match i with
    | none => some a
    | some j => if j = a then none else some (a + a - j)
  swap a := by
    rintro (_ | i)
    · simp
    · by_cases hi : i = a
      · simp [hi]
      have hx : a + a - i ≠ a := fun h => hi (add_left_cancel (sub_eq_iff_eq_add.mp h)).symm
      simp [hi, hx]
  ne a := by
    rintro (_ | i)
    · simp
    · by_cases hi : i = a
      · simp [hi]
      simp only [hi, ↓reduceIte, ne_eq, Option.some.injEq]
      exact fun h => hi (hd (sub_eq_iff_eq_add.mp h)).symm
  distinct i := by
    intro a b
    cases i with
    | none => exact Option.some.inj
    | some i =>
      by_cases ha : i = a <;> by_cases hb : i = b
      · exact fun _ => ha.symm.trans hb
      · subst a
        simp [hb]
      · subst b
        simp [ha]
      · simp only [ha, hb, ↓reduceIte, Option.some.injEq, sub_left_inj]
        exact fun h => hd h

/-- The usual round-robin schedule on one extra vertex and a cyclic
group of odd order. -/
def cyclic (m : ℕ) : MatchingFamily (Option (ZMod (2 * m + 1))) (ZMod (2 * m + 1)) :=
  roundRobin (by
    intro a b hab
    change a + a = b + b at hab
    have ht : (↑m + 1 : ZMod (2 * m + 1)) * 2 = 1 := by
      have hh := ZMod.natCast_self (2 * m + 1)
      push_cast at hh
      linear_combination hh
    rw [← one_mul a, ← one_mul b, ← ht, mul_assoc, mul_assoc, two_mul a, two_mul b, hab])

/-- Transport a family of matchings along a relabelling of sites. -/
def reindex {κ : Type*} (e : κ ≃ ι) : MatchingFamily κ β where
  mate a i := e.symm (M.mate a (e i))
  swap a i := by simp [(M.swap a) (e i)]
  ne a i := by simpa [Equiv.symm_apply_eq] using M.ne a (e i)
  distinct i _ _ h := M.distinct (e i) (e.symm.injective h)

variable [Fintype ι] [DecidableEq ι]

private def edge (i j : ι) : ι → F2 := fun t => if t = i ∨ t = j then 1 else 0

private def words : Option β → Finset (ι → F2)
  | none => {0, 1}
  | some a => univ.image fun i => edge i (M.mate a i)

private theorem weight {a : β} {y : ι → F2} (hy : y ∈ M.words (some a)) :
    hammingNorm y = 2 := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  have he : (univ.filter fun t => edge i (M.mate a i) t ≠ 0) = {i, M.mate a i} := by
    ext t
    by_cases ht : t = i <;> simp [edge, ht]
  rw [hammingNorm, he, card_pair (M.ne a i).symm]

private theorem occupied (a : β) (i : ι) :
    {y ∈ M.words (some a) | y i ≠ 0} = {edge i (M.mate a i)} := by
  ext y
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hy, hi⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have hx : i = j ∨ i = M.mate a j := by
      by_contra h
      exact hi (ite_eq_right h)
    rcases hx with rfl | rfl
    · rfl
    · funext t
      simp [edge, M.swap a j, or_comm]
  · rintro rfl
    exact ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, by simp [edge]⟩

private theorem card_words (a : β) :
    (M.words (some a)).card * 2 = Fintype.card ι := by
  calc
    _ = ∑ y ∈ M.words (some a), hammingNorm y := by
      rw [sum_congr rfl (fun y hy => M.weight hy)]
      simp
    _ = ∑ y ∈ M.words (some a), ∑ i, if y i ≠ 0 then 1 else (0 : ℕ) := by
      simp only [hammingNorm, sum_boole, Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      simp only [sum_boole, M.occupied, card_singleton]
      simp

private theorem unique (hn : 4 ≤ Fintype.card ι) {a b : Option β} {y : ι → F2}
    (ha : y ∈ M.words a) (hb : y ∈ M.words b) : a = b := by
  have hc (c : β) (h : y ∈ M.words (some c)) (h' : y ∈ M.words none) : False := by
    have hw := M.weight h
    rcases mem_insert.mp h' with rfl | he
    · simp at hw
    · rw [mem_singleton.mp he] at hw
      simp [hammingNorm] at hw
      omega
  match a, b with
  | none, none => rfl
  | some a, none => exact (hc a ha hb).elim
  | none, some b => exact (hc b hb ha).elim
  | some a, some b =>
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    have hh : edge i (M.mate a i) ∈ {y ∈ M.words (some b) | y i ≠ 0} :=
      mem_filter.mpr ⟨hb, by simp [edge]⟩
    rw [M.occupied, mem_singleton] at hh
    have he := congrFun hh (M.mate a i)
    exact congrArg some (M.distinct i (by simpa [edge, M.ne] using he))

private theorem separated (hn : 4 ≤ Fintype.card ι) {a b : Option β} {y z : ι → F2}
    (hy : y ∈ M.words a) (hz : z ∈ M.words b) {i : ι}
    (hg : ∀ t, t ≠ i → y t = z t) : y = z := by
  have hwt {c : Option β} {v : ι → F2} (hv : v ∈ M.words c) :
      hammingNorm v = 0 ∨ hammingNorm v = 2 ∨ hammingNorm v = Fintype.card ι := by
    cases c with
    | none =>
      rcases mem_insert.mp hv with rfl | he
      · simp
      · rw [mem_singleton.mp he]
        simp [hammingNorm]
    | some c => exact .inr (.inl (M.weight hv))
  have h1 := hwt hy
  have h2 := hwt hz
  have hstep {u v : ι → F2} (h : ∀ t, t ≠ i → u t = v t) (hu : u i = 0)
      (hv : v i ≠ 0) : hammingNorm v = hammingNorm u + 1 := by
    have hs : (univ.filter fun t => v t ≠ 0) = insert i (univ.filter fun t => u t ≠ 0) := by
      ext t
      by_cases ht : t = i
      · simp [ht, hv]
      · simp [ht, h t ht]
    rw [hammingNorm, hs, card_insert_of_notMem (by simp [hu])]
    rfl
  funext t
  by_cases ht : t = i
  · subst t
    by_cases hy' : y i = 0 <;> by_cases hz' : z i = 0
    · exact hy'.trans hz'.symm
    · have := hstep hg hy' hz'
      omega
    · have := hstep (fun t ht => (hg t ht).symm) hz' hy'
      omega
    · rw [F2.eq_one_of_ne_zero hy', F2.eq_one_of_ne_zero hz']
  · exact hg t ht

private noncomputable def mass (y : ι → F2) : ℝ :=
  if y = 0 then 1 - 2 / Fintype.card ι else 2 / Fintype.card ι

omit [DecidableEq ι] in
private theorem mass_nonneg (hn : 4 ≤ Fintype.card ι) (y : ι → F2) :
    0 ≤ mass y := by
  have h : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  unfold mass
  split
  · exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).2 (by linarith))
  · positivity

private theorem total (hn : 4 ≤ Fintype.card ι) (a : Option β) :
    ∑ y ∈ M.words a, mass y = 1 := by
  have h : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hp : (0 : ℝ) < Fintype.card ι := by linarith
  cases a with
  | none =>
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    simp [words, mass]
  | some a =>
    have hcard : ((M.words (some a)).card : ℝ) * 2 = Fintype.card ι := by
      exact_mod_cast M.card_words a
    have hmass (y : ι → F2) (hy : y ∈ M.words (some a)) :
        mass y = 2 / Fintype.card ι := by
      have hne : y ≠ 0 := fun he => by simpa [he] using M.weight hy
      simp [mass, hne]
    rw [sum_congr rfl hmass, sum_const, nsmul_eq_mul, ← mul_div_assoc, hcard, div_self hp.ne']

private theorem one_site (a : Option β) (i : ι) :
    ∑ y ∈ M.words a with y i ≠ 0, mass y = 2 / Fintype.card ι := by
  cases a with
  | none =>
    have : Nonempty ι := ⟨i⟩
    simp [words, mass, filter_insert, filter_singleton]
  | some a =>
    have hne : edge i (M.mate a i) ≠ 0 := fun h => by simpa [edge] using congrFun h i
    rw [M.occupied, sum_singleton, mass, ite_eq_right hne]

/-- The encoder indexed by a distinguished logical symbol and one
symbol for each matching. -/
noncomputable def encoder : Matrix (ι → F2) (Option β) ℂ :=
  Matrix.of fun y a => if y ∈ M.words a then (Real.sqrt (mass y) : ℂ) else 0

private theorem compress (hn : 4 ≤ Fintype.card ι) {E : Matrix (ι → F2) (ι → F2) ℂ}
    {i : ι} (he : E.IsSupportedOn {i}) (a b : Option β) [DecidableEq β] :
    (M.encoderᴴ * E * M.encoder) a b =
      if a = b then ∑ y ∈ M.words a, (mass y : ℂ) * E y y else 0 := by
  have hdiag (y z : ι → F2) :
      star (M.encoder y a) * E y z * M.encoder z b =
        if y = z then (if a = b then (if y ∈ M.words a then (mass y : ℂ) * E y y
          else 0) else 0) else 0 := by
    by_cases hy : y ∈ M.words a
    · by_cases hz : z ∈ M.words b
      · by_cases hyz : y = z
        · subst z
          have hab := M.unique hn hy hz
          subst b
          simp only [encoder, of_apply, hy, ↓reduceIte, Complex.star_def,
            Complex.conj_ofReal]
          rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (mass_nonneg hn y)]
        · have hdiff : ¬ ∀ t, t ≠ i → y t = z t := fun h =>
            hyz (M.separated hn hy hz h)
          push Not at hdiff
          obtain ⟨t, ht, h⟩ := hdiff
          rw [he.apply_eq_zero (by simpa using ht : t ∉ ({i} : Finset ι)) h]
          simp [hyz]
      · by_cases hyz : y = z
        · subst z
          have hab : a ≠ b := fun h => hz (h ▸ hy)
          simp [encoder, hz, hab]
        · simp [encoder, hz, hyz]
    · simp [encoder, hy]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, sum_mul, hdiag]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  split <;> simp [*]

section

variable [DecidableEq β]

/-- Each one-site operator compresses to a scalar, given by its
expectation in the diagonal state with excited-state population `2/n`. -/
theorem compress_singleton (hn : 4 ≤ Fintype.card ι) {E : Matrix (ι → F2) (ι → F2) ℂ}
    {i : ι} (he : E.IsSupportedOn {i}) :
    M.encoderᴴ * E * M.encoder =
      (E 0 0 + (2 / Fintype.card ι : ℂ) * (E 1 1 - E 0 0)) • (1 : Matrix (Option β) _ ℂ) := by
  have h (y : ι → F2) : (mass y : ℂ) * E y y =
      mass y * E 0 0 + (if y i ≠ 0 then (mass y : ℂ) else 0) * (E 1 1 - E 0 0) := by
    by_cases hy : y i = 0
    · have heq : E y y = E 0 0 :=
        he.apply_eq (by simpa) (by simpa) (by simp)
      simp [hy, heq]
    · have hy' := F2.eq_one_of_ne_zero hy
      have heq : E y y = E 1 1 :=
        he.apply_eq (by simpa using hy') (by simpa using hy') (by simp)
      rw [heq, ite_eq_left hy]
      ring
  ext a b
  rw [M.compress hn he, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · simp_rw [h]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_filter, ← Complex.ofReal_sum,
      ← Complex.ofReal_sum, M.total hn, M.one_site]
    simp
  · simp

/-- The matching encoder has orthonormal columns. -/
theorem isometry (hn : 4 ≤ Fintype.card ι) : M.encoderᴴ * M.encoder = 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  simpa using M.compress_singleton hn
    (isSupportedOn_one (X := fun _ => F2) ({i} : Finset ι))

end

variable [Fintype β]

/-- The matching code, with one extra logical word on the two
constant inputs. -/
noncomputable def code : QCode (ι → F2) := LinearMap.range M.encoder.mulVecLin

theorem finrank_code (hn : 4 ≤ Fintype.card ι) :
    finrank ℂ M.code = Fintype.card β + 1 := by
  classical
  rw [code, Matrix.finrank_range_mulVecLin_of_isometry (M.isometry hn), Fintype.card_option]

theorem distGE (hn : 4 ≤ Fintype.card ι) : M.code.DistGE 2 := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  intro S hs E he
  obtain ⟨i, hi⟩ := card_le_one_iff_subset_singleton.mp (show S.card ≤ 1 by omega)
  exact (mem_detectable_range_iff (M.isometry hn)).2
    ⟨_, M.compress_singleton hn ((show E.IsSupportedOn S from he).mono hi)⟩

theorem basisOverlap_zero (hn : 4 ≤ Fintype.card ι) :
    M.code.basisOverlap 0 = 1 - 2 / Fintype.card ι := by
  classical
  have hz (a : β) : (0 : ι → F2) ∉ M.words (some a) := fun h => by
    simpa using M.weight h
  rw [basisOverlap, Submodule.projMatrix_eq_mul_conjTranspose (M.isometry hn)
    (show LinearMap.range M.encoder.mulVecLin = M.code from rfl), Matrix.mul_apply,
    sum_eq_single none]
  · have he : (0 : ι → F2) ∈ M.words none := by simp [words]
    simp only [conjTranspose_apply, encoder, of_apply, he, ↓reduceIte, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (mass_nonneg hn _),
      Complex.ofReal_re]
    simp [mass]
  · rintro (_ | a) _ h
    · exact (h rfl).elim
    · simp [encoder, hz]
  · simp

end MatchingFamily

/-- The distance-two overlap bound is attained in every even length
at least four, with as many orthogonal logical words as physical sites. -/
theorem exists_matchingCode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 4 ≤ Fintype.card ι) (he : Even (Fintype.card ι)) :
    ∃ Q : QCode (ι → F2), Q.DistGE 2 ∧ finrank ℂ Q = Fintype.card ι ∧
      Q.basisOverlap 0 = 1 - 2 / Fintype.card ι := by
  obtain ⟨m, hm⟩ := he
  let r := m - 1
  have hcard : Fintype.card ι = Fintype.card (Option (ZMod (2 * r + 1))) := by
    rw [Fintype.card_option, ZMod.card]
    omega
  let M := (MatchingFamily.cyclic r).reindex (Fintype.equivOfCardEq hcard)
  refine ⟨M.code, M.distGE hn, ?_, M.basisOverlap_zero hn⟩
  rw [M.finrank_code hn, ← Fintype.card_option, ← hcard]

end QCode
