/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Quantum.Channel.Correction
import FTQCLean.Quantum.Channel.Operations
import FTQCLean.Quantum.Code.Erasure
import Mathlib.Data.ZMod.Basic

/-!
# Noise channels

The standard noise channels on one qubit, as Kraus families: the Pauli channels, with the
dephasing and depolarizing channels as special cases, the amplitude damping channel and the
erasure channel. For a register, the channels all of whose Kraus operators are errors on at
most `t` sites, and the erasure channels, are singled out by predicates on Kraus families.
The independent channel on a register is `KrausFamily.pi`.

A qubit has the basis type `ZMod 2`. The erasure channel maps a system with basis `α` to the
system with basis `Option α`, where `none` is the flag state of an erased system.

Source: Gottesman, Section 1.2, Definitions 1.2-1.5 and equation (1.27) (pp. 12-16);
Section 1.3, Definitions 1.6-1.10 (pp. 17-19).

## Main definitions

* `pauliChannel p`, `dephasingChannel p`, `depolarizingChannel p`: Definitions 1.4, 1.2, 1.3.
* `amplitudeDampingChannel p`: Definition 1.5.
* `erasureChannel α p`: the channel that erases the system with probability `p`.
* `KrausFamily.IsSiteErrors K t`: all Kraus operators are errors on at most `t` sites
  (Definition 1.9).
* `KrausFamily.IsErasures K t`: all Kraus operators erase a definite set of at most `t` sites
  (Definition 1.10).

## Main statements

* `isTP_pauliChannel`, `isTP_dephasingChannel`, `isTP_depolarizingChannel`,
  `isTP_amplitudeDampingChannel`, `isTP_erasureChannel`: these are quantum channels.
* `map_dephasingChannel`, `map_depolarizingChannel`: the formulas (1.11) and (1.20).
* `KrausFamily.IsSiteErrors.comp`, `KrausFamily.isSiteErrors_pi`: compositions and
  independent products of error maps on few sites.
* `KrausFamily.IsSiteErrors.exists_map_map_eq_smul`: a decoder for all `t`-site errors undoes
  every `t`-site error map up to a scalar (the algebraic half of Theorem 2.6).
* `QCode.DistGE.corrects_of_isSiteErrors`, `QCode.DistGE.corrects_of_isErasures`: a code of
  distance at least `2 t + 1`, respectively `t + 1`, corrects the Kraus operators of every such
  channel.
-/

open Matrix

-- STAND-IN for the Pauli representation layer: the three Pauli matrices of one qubit on the
-- basis type `ZMod 2`. Assumed: `X` flips the basis state, `Z` is diagonal with entries `1`
-- and `-1`, `Y = i X Z`, and all three are unitary.
section StandIn

namespace Matrix

/-- The Pauli matrix `X` of one qubit: the bit flip. -/
def pauliX : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = b + 1 then 1 else 0

/-- The Pauli matrix `Z` of one qubit: the phase flip. -/
def pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a ↦ if a = 0 then 1 else -1

/-- The Pauli matrix `Y = i X Z` of one qubit. -/
def pauliY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Complex.I • (pauliX * pauliZ)

/-- A sum over the two basis states of a qubit. -/
theorem sum_zmod_two (f : ZMod 2 → ℂ) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- Every basis state of a qubit is `0` or `1`. -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The Pauli matrix `X` is unitary. -/
theorem pauliX_conjTranspose_mul_self : pauliXᴴ * pauliX = 1 := by
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, pauliX, conjTranspose_apply, of_apply,
    Matrix.one_apply]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [F2.add_self 1]

/-- The Pauli matrix `Z` is unitary. -/
theorem pauliZ_conjTranspose_mul_self : pauliZᴴ * pauliZ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, pauliZ, conjTranspose_apply, diagonal_apply,
    Matrix.one_apply]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> simp

/-- The Pauli matrix `Y` is unitary. -/
theorem pauliY_conjTranspose_mul_self : pauliYᴴ * pauliY = 1 := by
  ext a b
  simp only [pauliY, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_apply]
  simp only [Matrix.mul_apply, sum_zmod_two, pauliZ, pauliX, conjTranspose_apply, diagonal_apply,
    Matrix.one_apply, of_apply]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [F2.add_self 1]

/-- The Pauli matrix `X` is an involution. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  have h : pauliXᴴ = pauliX := by
    ext a b
    simp only [pauliX, conjTranspose_apply, of_apply]
    rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
      simp [F2.add_self 1]
  simpa [h] using pauliX_conjTranspose_mul_self

/-- The Pauli matrix `Z` is an involution. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  have h : pauliZᴴ = pauliZ := by
    ext a b
    simp only [pauliZ, conjTranspose_apply, diagonal_apply]
    rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> simp
  simpa [h] using pauliZ_conjTranspose_mul_self

/-- Two qubit matrices are equal when their four entries are. -/
theorem qubit_ext {A B : Matrix (ZMod 2) (ZMod 2) ℂ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext a b
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    assumption

end Matrix

end StandIn

section Qubit

/-- The Pauli channel on one qubit with probabilities `p 0`, `p 1`, `p 2`, `p 3` for the
identity, `X`, `Y`, `Z` (Gottesman, Definition 1.4, p. 15). The channels on several qubits
whose Kraus operators are tensor products of Pauli matrices, Definition 1.7, are built from
the Pauli group. -/
noncomputable def pauliChannel (p : Fin 4 → ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  KrausFamily.mixture p ![1, pauliX, pauliY, pauliZ]

/-- The dephasing channel with probability `p` of a phase flip
(Gottesman, Definition 1.2, p. 12). -/
noncomputable def dephasingChannel (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  KrausFamily.mixture ![1 - p, p] ![1, pauliZ]

/-- The depolarizing channel: each of `X`, `Y`, `Z` with probability `p / 3`
(Gottesman, Definition 1.3, p. 13). -/
noncomputable def depolarizingChannel (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  pauliChannel ![1 - p, p / 3, p / 3, p / 3]

/-- The amplitude damping channel with decay probability `p`
(Gottesman, Definition 1.5, p. 15): the Kraus operators are the diagonal matrix with entries
`1` and `√(1 - p)`, and `√p` times the matrix unit that sends the basis state `1` to the
basis state `0`. -/
noncomputable def amplitudeDampingChannel (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  ⟨Fin 2, ![Matrix.diagonal fun a ↦ if a = 0 then 1 else ((√(1 - p) : ℝ) : ℂ),
    ((√p : ℝ) : ℂ) • Matrix.single 0 1 1]⟩

/-- A Pauli channel whose weights form a probability distribution is a quantum channel
(Gottesman, Definition 1.4, p. 15). -/
theorem isTP_pauliChannel {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (pauliChannel p).IsTP := by
  refine KrausFamily.isTP_mixture hp hsum fun i ↦ ?_
  fin_cases i
  exacts [by simp, pauliX_conjTranspose_mul_self, pauliY_conjTranspose_mul_self,
    pauliZ_conjTranspose_mul_self]

/-- The dephasing channel with `0 ≤ p ≤ 1` is a quantum channel
(Gottesman, Definition 1.2, p. 12). -/
theorem isTP_dephasingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (dephasingChannel p).IsTP := by
  refine KrausFamily.isTP_mixture (fun i ↦ ?_) (by simp [Fin.sum_univ_two]) fun i ↦ ?_
  · fin_cases i
    exacts [sub_nonneg.mpr hp1, hp]
  · fin_cases i
    exacts [by simp, pauliZ_conjTranspose_mul_self]

/-- The dephasing channel maps `ρ` to `(1 - p) ρ + p Z ρ Zᴴ`
(Gottesman, equation (1.11), p. 12). -/
theorem map_dephasingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (dephasingChannel p).map ρ =
      ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • (pauliZ * ρ * pauliZᴴ) := by
  have hw : ∀ i, 0 ≤ (![1 - p, p] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i
    exacts [sub_nonneg.mpr hp1, hp]
  rw [dephasingChannel, KrausFamily.map_mixture hw, Fin.sum_univ_two]
  simp

/-- The depolarizing channel with `0 ≤ p ≤ 1` is a quantum channel
(Gottesman, Definition 1.3, p. 13). -/
theorem isTP_depolarizingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (depolarizingChannel p).IsTP := by
  refine isTP_pauliChannel (fun i ↦ ?_) ?_
  · fin_cases i <;> simp <;> linarith
  · simp only [Fin.sum_univ_four]
    simp
    ring

/-- The depolarizing channel maps `ρ` to
`(1 - p) ρ + (p / 3) (X ρ Xᴴ + Y ρ Yᴴ + Z ρ Zᴴ)` (Gottesman, equation (1.20), p. 13). -/
theorem map_depolarizingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ = ((1 - p : ℝ) : ℂ) • ρ +
      ((p / 3 : ℝ) : ℂ) • (pauliX * ρ * pauliXᴴ + pauliY * ρ * pauliYᴴ + pauliZ * ρ * pauliZᴴ) := by
  have hw : ∀ i, 0 ≤ (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp <;> linarith
  rw [depolarizingChannel, pauliChannel, KrausFamily.map_mixture hw, Fin.sum_univ_four]
  simp [smul_add, add_assoc]

/-- The amplitude damping channel with `0 ≤ p ≤ 1` is a quantum channel
(Gottesman, Definition 1.5, p. 15). -/
theorem isTP_amplitudeDampingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (amplitudeDampingChannel p).IsTP := by
  change ∑ i : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  ext a b
  simp only [amplitudeDampingChannel, Matrix.add_apply, Matrix.mul_apply, sum_zmod_two,
    conjTranspose_apply, Matrix.one_apply]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt hp,
      Real.mul_self_sqrt (sub_nonneg.mpr hp1)]

end Qubit

section Erasure

/-- The erasure channel on a system with basis `α`: with probability `1 - p` the system is
kept, and with probability `p` it is replaced by the flag state `none`
(Gottesman, equation (1.27), p. 16, for photon loss; Definition 1.6, p. 17). The Kraus
operators are `√(1 - p)` times the inclusion and, for each basis state `a`, `√p` times the
operator that sends `a` to the flag.

**Book note:** the 2024 draft printed equation (1.27) with the factors `1 - p` and `p`, which
are not trace preserving for `0 < p < 1`; the 2026 draft has the correct factors `√(1 - p)` and
`√p`, as here.

**Book ambiguity:** Definition 1.6 calls an erasure error an operator that maps all states of
the qubit to the flag state. A single such operator is not trace preserving; the channel that
erases with certainty is this one at `p = 1`, with one Kraus operator for each basis state. -/
noncomputable def erasureChannel (α : Type) [Fintype α] [DecidableEq α] (p : ℝ) :
    KrausFamily α (Option α) :=
  ⟨Option α, fun j ↦ j.elim
    (((√(1 - p) : ℝ) : ℂ) • Matrix.of fun (a : Option α) (b : α) ↦ if a = some b then 1 else 0)
    fun x ↦ ((√p : ℝ) : ℂ) • Matrix.single none x 1⟩

/-- The erasure channel with `0 ≤ p ≤ 1` is a quantum channel
(Gottesman, equation (1.27), p. 16, with the corrected factors). -/
theorem isTP_erasureChannel (α : Type) [Fintype α] [DecidableEq α] {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1) : (erasureChannel α p).IsTP := by
  have hV : (Matrix.of fun (a : Option α) (b : α) ↦ if a = some b then (1 : ℂ) else 0)ᴴ *
      Matrix.of (fun (a : Option α) (b : α) ↦ if a = some b then (1 : ℂ) else 0) = 1 := by
    ext b b'
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hF : ∑ x : α, (Matrix.single (none : Option α) x (1 : ℂ))ᴴ *
      Matrix.single (none : Option α) x (1 : ℂ) = 1 := by
    simp only [conjTranspose_single, star_one, single_mul_single_same, mul_one]
    exact Matrix.sum_single_one
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ j : Option α, ((erasureChannel α p).op j)ᴴ * (erasureChannel α p).op j) = 1
  rw [Fintype.sum_option]
  dsimp only [erasureChannel]
  simp only [Option.elim_none, Option.elim_some, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hp, Real.mul_self_sqrt (sub_nonneg.mpr hp1), hV, ← Finset.smul_sum, hF]
  rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]

end Erasure

section Register

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- All Kraus operators of the family are errors on at most `t` sites: sums of operators each
supported on at most `t` sites (Gottesman, Definition 1.9, p. 18). A trace-preserving family
of this kind is a `t`-site error channel, and a general one a `t`-site error map. The
property belongs to the family; a map has it when some Kraus family of the map does. -/
def KrausFamily.IsSiteErrors (K : KrausFamily (∀ i, X i) (∀ i, X i)) (t : ℕ) : Prop :=
  ∀ j, K.op j ∈ siteErrors X t

omit [∀ i, Fintype (X i)] in
/-- Every Kraus operator of the family erases a definite set of at most `t` sites: it is a
linear combination of the erasure errors on one such set
(Gottesman, Definition 1.10, p. 18). The set may differ from one Kraus operator to
another, but no Kraus operator is a superposition of erasures of different sets. -/
def KrausFamily.IsErasures (K : KrausFamily (∀ i, X i) (∀ i, Option (X i))) (t : ℕ) : Prop :=
  ∀ j, ∃ S : Finset ι, S.card ≤ t ∧ K.op j ∈ Submodule.span ℂ (Set.range (erasureOp (X := X) S))

/-- Composing an `s`-site error map after a `t`-site error map gives an `(s + t)`-site error
map: the weights of the Kraus operators add (Gottesman, Definition 1.9, p. 18). -/
theorem KrausFamily.IsSiteErrors.comp {L K : KrausFamily (∀ i, X i) (∀ i, X i)} {s t : ℕ}
    (hL : L.IsSiteErrors s) (hK : K.IsSiteErrors t) : (L.comp K).IsSiteErrors (s + t) :=
  fun p ↦ mul_mem_siteErrors (hL p.1) (hK p.2)

omit [∀ i, Fintype (X i)] in
/-- A product operator whose factors off `S` are multiples of the identity is a multiple of
the product operator with the same factors on `S` and the identity elsewhere. -/
theorem piKron_eq_smul_piKron_ite (S : Finset ι) (B : ∀ i, Matrix (X i) (X i) ℂ) (c : ι → ℂ)
    (hc : ∀ i ∉ S, B i = c i • 1) :
    piKron B = (∏ i, if i ∈ S then 1 else c i) • piKron fun i ↦ if i ∈ S then B i else 1 := by
  ext x y
  simp only [piKron_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, hc i hi, Matrix.one_apply]

/-- An independent product of Kraus families in which every site outside a set `S` of at most
`t` sites carries only multiples of the identity is a `t`-site error map
(Gottesman, Definitions 1.8 and 1.9, pp. 17-18). -/
theorem KrausFamily.isSiteErrors_pi {K : ∀ i, KrausFamily (X i) (X i)} {S : Finset ι} {t : ℕ}
    (hS : S.card ≤ t) (hK : ∀ i ∉ S, ∀ k, ∃ c : ℂ, (K i).op k = c • 1) :
    (KrausFamily.pi K).IsSiteErrors t := by
  intro j
  choose c hc using hK
  change piKron (fun i ↦ (K i).op (j i)) ∈ _
  rw [piKron_eq_smul_piKron_ite S _
    (fun i ↦ if h : i ∈ S then 1 else c i h (j i)) fun i hi ↦ by simp [hi, hc i hi]]
  exact ((isSupportedOn_piKron_ite S _).smul _).mem_siteErrors hS

/-- A decoder for the errors `𝓔` acts on encoded states, after any Kraus family whose
operators lie in `𝓔`, as multiplication by one scalar (Gottesman, Proposition 2.2, p. 31,
summed over the Kraus operators). No trace preservation of the family is assumed. -/
theorem IsQECCWith.exists_map_map_eq_smul {n m k : Type} [Fintype n] [Fintype m] [Fintype k]
    [DecidableEq m] {U : Matrix n k ℂ} {D : KrausFamily m k} {𝓔 : Set (Matrix m n ℂ)}
    (h : IsQECCWith U D 𝓔) {N : KrausFamily n m} (hN : ∀ i, N.op i ∈ 𝓔) :
    ∃ c : ℂ, ∀ ρ : Matrix k k ℂ, D.map (N.map (U * ρ * Uᴴ)) = c • ρ := by
  choose c hc using fun i ↦ h.map_conj (hN i)
  refine ⟨∑ i, c i, fun ρ ↦ ?_⟩
  rw [KrausFamily.map_apply N, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hc i ρ]
  simp only [Matrix.mul_assoc]

/-- **Exact correction of a `t`-site error map** (Gottesman, the algebraic half of
Theorem 2.6, p. 34): a decoder for all `t`-site errors undoes, on encoded states and up to
one scalar, every map whose Kraus operators are errors on at most `t` sites. -/
theorem KrausFamily.IsSiteErrors.exists_map_map_eq_smul {k : Type} [Fintype k]
    {U : Matrix (∀ i, X i) k ℂ} {D : KrausFamily (∀ i, X i) k} {t : ℕ}
    (hD : IsQECCWith U D (siteErrors X t)) {K : KrausFamily (∀ i, X i) (∀ i, X i)}
    (hK : K.IsSiteErrors t) :
    ∃ c : ℂ, ∀ ρ : Matrix k k ℂ, D.map (K.map (U * ρ * Uᴴ)) = c • ρ :=
  hD.exists_map_map_eq_smul hK

/-- A code of distance at least `2 t + 1` corrects the Kraus operators of every channel made
of errors on at most `t` sites (Gottesman, Corollary 2.8, p. 37, for Definition 1.9). -/
theorem QCode.DistGE.corrects_of_isSiteErrors {Q : QCode (∀ i, X i)} {t : ℕ}
    (h : QCode.DistGE Q (2 * t + 1)) {K : KrausFamily (∀ i, X i) (∀ i, X i)}
    (hK : K.IsSiteErrors t) : QCode.Corrects Q (Set.range K.op) :=
  (QCode.distGE_iff_corrects_siteErrors.mp h).mono (Set.range_subset_iff.mpr hK)

/-- A code of distance at least `t + 1` corrects the Kraus operators of every erasure channel
on at most `t` sites (Gottesman, Theorem 2.10, p. 39, for Definition 1.10). -/
theorem QCode.DistGE.corrects_of_isErasures {Q : QCode (∀ i, X i)} {t : ℕ}
    (h : QCode.DistGE Q (t + 1)) {K : KrausFamily (∀ i, X i) (∀ i, Option (X i))}
    (hK : K.IsErasures t) : QCode.Corrects Q (Set.range K.op) := by
  choose S hS hmem using hK
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  refine QCode.conjTranspose_mul_mem_of_mem_span (fun E hE F hF ↦ ?_) (hmem i) (hmem j)
  obtain ⟨x, rfl⟩ := hE
  obtain ⟨y, rfl⟩ := hF
  rw [conjTranspose_erasureOp_mul_erasureOp]
  split_ifs
  · exact h (S i) (Nat.lt_succ_of_le (hS i)) (isSupportedOn_placeOn _ _)
  · exact zero_mem _

end Register
