/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Basic
import FTQCLean.Quantum.Register.Support
import FTQCLean.ForMathlib.Matrix.EuclideanBridge
import Mathlib.Data.ENat.Lattice
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# The distance of a quantum code

For a code `Q` on a register, "`Q` has distance at least `d`" means that every operator of
weight less than `d` is detectable. This predicate, `QCode.DistGE Q d`, is the working notion:
it is what constructions prove and what theorems about codes use. The distance itself,
`QCode.distance Q`, is the least weight of an operator that is not detectable; it is an
extended natural number, equal to `⊤` when every operator is detectable, which happens exactly
for codes of dimension at most one.

Source: Gottesman, Section 2.5.4 and 2.5.5: Definition 2.3, Corollary 2.8, Notation 2.4
(p. 37), the converse of Corollary 2.8 (p. 38), Theorem 2.9 (second part, p. 38),
Theorem 2.10 (p. 39).

## Main definitions

* `QCode.DistGE Q d`: the code `Q` has distance at least `d`.
* `QCode.distance Q`: the distance of `Q`, in `ℕ∞`.
* `QCode.HasParams Q K d`: `Q` has dimension `K` and distance at least `d`; for a register of
  `n` sites of local dimension `q` this is an `((n, K, d))_q` code in the sense that its true
  distance is at least `d`.

## Main statements

* `QCode.le_distance_iff`: `d ≤ distance Q` exactly when `Q` has distance at least `d`.
* `QCode.distGE_succ_iff_siteErrors_le`: distance at least `d + 1` means that all `d`-site
  errors are detectable (Theorem 2.9, second part).
* `QCode.distGE_iff_corrects_siteErrors`: distance at least `2 t + 1` exactly when the code
  corrects all `t`-site errors (Corollary 2.8 and its converse).
* `QCode.distGE_iff_corrects_supportedOperators`: distance at least `d` exactly when, for every
  set of fewer than `d` sites, the code corrects all errors supported on it (Theorem 2.10 for
  located errors).
* `QCode.distance_eq_top_of_finrank_le_one`, `QCode.distance_le_card_of_two_le_finrank`,
  `QCode.distance_eq_top_iff`: the distance is `⊤` exactly for codes of dimension at most one,
  and otherwise at most the number of sites.
-/

open Matrix

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- The code `Q` on the register `X` has distance at least `d`: every operator supported on a
set of fewer than `d` sites is detectable (Gottesman, Definition 2.3, p. 37). Equivalently,
every operator of weight less than `d` is detectable (`QCode.distGE_iff_opWeight`).

**Book ambiguity:** Definition 2.3 defines the distance as the minimum weight of an operator
`F` with `⟨ψ|F|φ⟩ ≠ c(F) ⟨ψ|φ⟩`, without saying how `c(F)` and the codewords are quantified.
The reading that makes Corollary 2.8 and Theorem 2.9 true is: `F` is not detectable, that is,
there is no constant `c` for which the equation holds for all pairs of codewords. -/
def DistGE (Q : QCode (∀ i, X i)) (d : ℕ) : Prop :=
  ∀ S : Finset ι, S.card < d → Detects Q (supportedOperators X S)

/-- Distance at least `d` in terms of weight: every operator of weight less than `d` is
detectable. -/
theorem distGE_iff_opWeight {Q : QCode (∀ i, X i)} {d : ℕ} :
    DistGE Q d ↔ ∀ E : Matrix (∀ i, X i) (∀ i, X i) ℂ, E.opWeight < d → E ∈ detectable Q :=
  ⟨fun h E hE ↦ h E.opSupport hE (isSupportedOn_opSupport E),
    fun h _ hS _ hE ↦ h _ ((Matrix.IsSupportedOn.opWeight_le hE).trans_lt hS)⟩

/-- Distance at least `d` implies distance at least every `d' ≤ d`. -/
theorem DistGE.mono {Q : QCode (∀ i, X i)} {d d' : ℕ} (h : DistGE Q d) (hd : d' ≤ d) :
    DistGE Q d' :=
  fun S hS ↦ h S (hS.trans_le hd)

/-- A subcode has at least the distance of the code. -/
theorem DistGE.anti {Q Q' : QCode (∀ i, X i)} {d : ℕ} (h : DistGE Q' d) (hQ : Q ≤ Q') :
    DistGE Q d :=
  fun S hS ↦ (h S hS).trans (detectable_antitone hQ)

/-- Every code has distance at least `0`. -/
@[simp]
theorem distGE_zero (Q : QCode (∀ i, X i)) : DistGE Q 0 :=
  fun _ hS ↦ absurd hS (Nat.not_lt_zero _)

/-- **Detection of `d` errors** (Gottesman, Theorem 2.9, second part, p. 38): a code has
distance at least `d + 1` exactly when it detects every `d`-site error. -/
theorem distGE_succ_iff_siteErrors_le {Q : QCode (∀ i, X i)} {d : ℕ} :
    DistGE Q (d + 1) ↔ siteErrors X d ≤ detectable Q := by
  constructor
  · exact fun h ↦ iSup_le fun S ↦ h S (Nat.lt_succ_of_le S.property)
  · exact fun h S hS E hE ↦ h (Matrix.IsSupportedOn.mem_siteErrors hE (Nat.lt_succ_iff.mp hS))

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- An operator supported on the empty set of sites is a multiple of the identity: its entries
vanish off the diagonal and are constant on it. -/
theorem _root_.Matrix.IsSupportedOn.exists_eq_smul_one_of_empty
    {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hA : A.IsSupportedOn ∅) : ∃ c : ℂ, A = c • 1 := by
  rcases isEmpty_or_nonempty (∀ i, X i) with h | ⟨⟨σ₀⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  refine ⟨A σ₀ σ₀, Matrix.ext fun σ τ ↦ ?_⟩
  by_cases hστ : σ = τ
  · subst hστ
    simpa using hA.2 σ σ σ₀ σ₀ (by simp) (by simp) (by simp) (by simp)
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hστ
    simp [hA.apply_eq_zero (Finset.notMem_empty v) hv, hστ]

/-- Every code has distance at least `1`: the operators of weight `0` are the multiples of the
identity. -/
theorem distGE_one (Q : QCode (∀ i, X i)) : DistGE Q 1 := by
  intro S hS E hE
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hS)
  obtain ⟨c, rfl⟩ := Matrix.IsSupportedOn.exists_eq_smul_one_of_empty hE
  exact Submodule.smul_mem _ c (one_mem_detectable Q)

/-- **Error correction from distance** (Gottesman, Corollary 2.8, p. 37, and its converse,
p. 38): a code has distance at least `2 t + 1` exactly when it corrects all `t`-site errors.
The forward direction is the corollary: a code of distance `d` corrects `⌊(d - 1) / 2⌋`
errors.

**Book erratum:** the converse is argued on p. 38 with "weight `2 t` errors"; the operators
`Eᴴ F` with `E`, `F` of weight at most `t` have weight at most `2 t`, and it is their span,
all errors of weight at most `2 t`, that the argument needs and that is used here. -/
theorem distGE_iff_corrects_siteErrors {Q : QCode (∀ i, X i)} {t : ℕ} :
    DistGE Q (2 * t + 1) ↔ Corrects Q (siteErrors X t : Set (Matrix (∀ i, X i) _ ℂ)) := by
  rw [distGE_succ_iff_siteErrors_le, two_mul]
  constructor
  · exact fun h E hE F hF ↦ h (mul_mem_siteErrors (conjTranspose_mem_siteErrors hE) hF)
  · intro h
    refine (siteErrors_add_le_span_mul t t).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨E, hE, F, hF, rfl⟩
    exact h E hE F hF

/-- A code of distance at least `2 t + 1` corrects every set of errors of weight at most
`t`. -/
theorem DistGE.corrects {Q : QCode (∀ i, X i)} {t : ℕ} (h : DistGE Q (2 * t + 1))
    {𝓔 : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ)} (h𝓔 : ∀ E ∈ 𝓔, E.opWeight ≤ t) :
    Corrects Q 𝓔 :=
  (distGE_iff_corrects_siteErrors.mp h).mono fun E hE ↦ mem_siteErrors_of_opWeight_le (h𝓔 E hE)

/-- **Correction of located errors** (Gottesman, Theorem 2.10, p. 39, in the form with
errors on the physical space): a code has distance at least `d` exactly when, for every set
`S` of fewer than `d` sites, it corrects the set of all operators supported on `S`. The
recovery may depend on `S`, since the location of the errors is known. The statement with
erasure errors that map into a larger space is `QCode.distGE_succ_iff_corrects_erasureErrors`.
-/
theorem distGE_iff_corrects_supportedOperators {Q : QCode (∀ i, X i)} {d : ℕ} :
    DistGE Q d ↔ ∀ S : Finset ι, S.card < d →
      Corrects Q (supportedOperators X S : Set (Matrix (∀ i, X i) _ ℂ)) := by
  constructor
  · exact fun h S hS E hE F hF ↦ h S hS (mul_mem (star_mem hE) hF)
  · exact fun h S hS ↦ (h S hS).detects (one_mem _)

/-- The distance of the code `Q` on the register `X`: the least weight of an operator that is
not detectable (Gottesman, Definition 2.3, p. 37). It is `⊤` when every operator is
detectable, which is the case exactly for codes of dimension at most one; the book leaves the
distance of such codes undefined, and no statement of the book about general codes uses it. -/
noncomputable def distance (Q : QCode (∀ i, X i)) : ℕ∞ :=
  ⨅ E : {E : Matrix (∀ i, X i) (∀ i, X i) ℂ // E ∉ detectable Q}, (E.val.opWeight : ℕ∞)

/-- `d ≤ distance Q` exactly when `Q` has distance at least `d`. -/
theorem le_distance_iff {Q : QCode (∀ i, X i)} {d : ℕ} :
    (d : ℕ∞) ≤ distance Q ↔ DistGE Q d := by
  rw [distance, le_iInf_iff, distGE_iff_opWeight]
  constructor
  · intro h E hE
    by_contra hmem
    exact absurd (Nat.cast_le.mp (h ⟨E, hmem⟩)) (not_le.mpr hE)
  · exact fun h E ↦ Nat.cast_le.mpr (not_lt.mp fun hlt ↦ E.property (h E.val hlt))

omit [∀ i, DecidableEq (X i)] in
/-- On a code of dimension at most one every operator is detectable: every sesquilinear form
on a line is a multiple of the inner product. -/
theorem mem_detectable_of_finrank_le_one {Q : QCode (∀ i, X i)}
    (hQ : Module.finrank ℂ Q ≤ 1) (E : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    E ∈ detectable Q := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hQ
  refine mem_detectable_iff_diag.mpr
    ⟨(star v.val ⬝ᵥ (E *ᵥ v.val)) / (star v.val ⬝ᵥ v.val), fun ψ hψ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hv ⟨ψ, hψ⟩
  obtain rfl : a • v.val = ψ := congrArg Subtype.val ha
  by_cases h0 : v.val = 0
  · simp [h0]
  have hne : star v.val ⬝ᵥ v.val ≠ 0 := fun h ↦ h0 (star_dotProduct_self_eq_zero.mp h)
  simp only [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp

omit [∀ i, DecidableEq (X i)] in
/-- A code of dimension at most one has distance `⊤`: every operator is detectable. -/
theorem distance_eq_top_of_finrank_le_one {Q : QCode (∀ i, X i)}
    (hQ : Module.finrank ℂ Q ≤ 1) : distance Q = ⊤ :=
  iInf_eq_top.mpr fun E ↦ (E.property (mem_detectable_of_finrank_le_one hQ E.val)).elim

omit [∀ i, DecidableEq (X i)] in
/-- A code of dimension at least two has an operator that is not detectable: for orthonormal
codewords `ψ`, `φ` the operator `|ψ⟩⟨φ|` has `⟨ψ, E φ⟩ = 1` while `⟨ψ, φ⟩ = 0`. -/
theorem exists_notMem_detectable_of_two_le_finrank {Q : QCode (∀ i, X i)}
    (hQ : 2 ≤ Module.finrank ℂ Q) : ∃ E : Matrix (∀ i, X i) (∀ i, X i) ℂ, E ∉ detectable Q := by
  obtain ⟨V, hV, hQV⟩ := Submodule.exists_isometry_range_eq Q
  let j₀ : Fin (Module.finrank ℂ Q) := ⟨0, by omega⟩
  let j₁ : Fin (Module.finrank ℂ Q) := ⟨1, by omega⟩
  have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hmem : ∀ x, V *ᵥ x ∈ Q := fun x ↦
    hQV.le (LinearMap.mem_range_self V.mulVecLin x)
  refine ⟨V * Matrix.single j₀ j₁ (1 : ℂ) * Vᴴ, fun hE ↦ ?_⟩
  obtain ⟨c, hc⟩ := hE
  have h := hc _ (hmem (Pi.single j₀ 1)) _ (hmem (Pi.single j₁ 1))
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, star_mulVec_dotProduct_mulVec, hV,
    Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one, ← Matrix.mul_assoc, hV,
    Matrix.one_mul, star_single_dotProduct_mulVec_single, one_mulVec] at h
  simp [hj] at h

omit [∀ i, DecidableEq (X i)] in
/-- A code of dimension at least two has a finite distance, at most the number of sites. -/
theorem distance_le_card_of_two_le_finrank {Q : QCode (∀ i, X i)}
    (hQ : 2 ≤ Module.finrank ℂ Q) : distance Q ≤ (Fintype.card ι : ℕ∞) := by
  obtain ⟨E, hE⟩ := exists_notMem_detectable_of_two_le_finrank hQ
  exact (iInf_le _ ⟨E, hE⟩).trans (Nat.cast_le.mpr (Matrix.opWeight_le_card E))

omit [∀ i, DecidableEq (X i)] in
/-- The distance of a code is `⊤` exactly when the code has dimension at most one. -/
theorem distance_eq_top_iff {Q : QCode (∀ i, X i)} :
    distance Q = ⊤ ↔ Module.finrank ℂ Q ≤ 1 := by
  refine ⟨fun h ↦ not_lt.mp fun hQ ↦ ?_, distance_eq_top_of_finrank_le_one⟩
  have := distance_le_card_of_two_le_finrank hQ
  rw [h, top_le_iff] at this
  exact ENat.natCast_ne_top _ this

/-- The code `Q` has dimension `K` and distance at least `d`. For a register of `n` sites of
local dimension `q` this is the property of being an `((n, K, d))_q` code, with `d` read as a
lower bound for the distance (Gottesman, Notation 2.4, p. 37). The number of sites and the
local dimensions are those of the register and are not repeated. That the distance is exactly
`d` is `QCode.distance Q = d`.

**Book ambiguity:** the book uses `((n, K, d))` both for the exact distance and, as it says
on p. 38, for a code considered "to have a distance less than its true distance". The
predicate here is the second, monotone reading. -/
structure HasParams (Q : QCode (∀ i, X i)) (K d : ℕ) : Prop where
  /-- The dimension of the code. -/
  finrank_eq : Module.finrank ℂ Q = K
  /-- The distance of the code is at least `d`. -/
  distGE : DistGE Q d

/-- An `((n, K, d))` code is an `((n, K, d'))` code for every `d' ≤ d`. -/
theorem HasParams.mono {Q : QCode (∀ i, X i)} {K d d' : ℕ} (h : HasParams Q K d)
    (hd : d' ≤ d) : HasParams Q K d' :=
  ⟨h.finrank_eq, h.distGE.mono hd⟩

end QCode
