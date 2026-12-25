/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.CapacityConverse
import FTQCLean.Quantum.Channel.ErasureCapacity
import QICLean.ManyBody.Entropy.RegionEntropyInequalities

/-!
# The converse for the erasure channel and `Q(E_p) = max(0, 1 - 2p)`

Bennett, DiVincenzo and Smolin (1997) determined the quantum capacity of the erasure channel:
`Q(E_p) = max(0, 1 - 2p)` for qubits. The lower bound is proved in
`FTQCLean.Quantum.Channel.ErasureCapacity` and the vanishing for `p ≥ 1/2` in
`FTQCLean.Quantum.Channel.NoCloningCapacity`. This file proves the upper bound
`Q(E_p) ≤ (1 - 2p) log₂ d` for `p ≤ 1/2` on a `d`-dimensional system
(`quantumCapacity_erasureChannel_le`) and assembles `Q(E_p) = max(0, 1 - 2p)` for qubits
(`quantumCapacity_erasureChannel_qubit`).

By the coherent-information bound of `FTQCLean.Quantum.Channel.CapacityConverse`, it suffices
to bound the coherent information of `n` uses of `E_p` on an encoded half `τ` of a maximally
entangled state by `(1 - 2p) n log d`. The argument is the no-cloning argument of
Bennett–DiVincenzo–Smolin, made entropic:

* **Flags.** The output of `E_p^{⊗n}` is an orthogonal mixture of the erasure patterns `S`, so
  its conditional entropy is the average `∑_S p^{|S|} (1 - p)^{n - |S|} S(R | B_{Sᶜ})` of the
  conditional entropies of the reference given the unerased inputs
  (`refCondEntropy_blockExt_erasureChannel`, from the entropy of an orthogonal direct sum,
  `traceEntropy_sum_isometry_conj`).
* **Purification.** The encoder, its environment `G`, the inputs and the reference carry a pure
  state (`codeVector`), whose regional entropies give these conditional entropies
  (`refCondEntropy_erasedState`): `S(R | B_{Sᶜ}) = S(Sᶜ ∪ R) - S(Sᶜ)`.
* **No-cloning between complementary patterns.** For `E ⊆ H`, with `X = H \ E`, `Y = E`,
  `Z = Hᶜ`, subadditivity and strong subadditivity for the pure state (weak monotonicity,
  `S(X) + S(Y) ≤ S(RZX) + S(RZY)`) give
  `-S(R | XZ) - S(R | YZ) ≤ 2 S(Z) ≤ 2 |Hᶜ| log d` (`erasureCoherent_add_le`).
* **Pairing.** Erasure with probability `p ≤ 1/2` is a set `H` of probability `2p`, each site
  of which is erased with probability `1/2` (`erasureWeight_eq_sum`); pairing `E` with `H \ E`
  bounds the average coherent information by `(1 - 2p) n log d`
  (`sum_erasureWeight_mul_le_of_pairing`, `neg_refCondEntropy_erasureChannel_le`).

A code of rate `R` and fidelity `1 - ε` then has `(1 - 2√ε)(R - ε) n log 2 ≤ (1 - 2p) n log d + 3`
(`CapacityCode.log_le_erasureChannel`), and letting `n → ∞`, `ε → 0` gives
`R ≤ (1 - 2p) log₂ d` (`IsAchievableQRate.le_erasureChannel`).

The pure-state region calculus (subadditivity, strong subadditivity, complementary regions) is
QICLean's `ManyBody.regionEntropy`.

Sources: C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, *Capacities of quantum erasure
channels*, Phys. Rev. Lett. 78 (1997) 3217; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (2026 draft), Chapter 19; M. M. Wilde, *Quantum Information Theory*, 2nd ed.,
Section 24.7.

## Main definitions

* `siteDim`, `dataSites`, `refSite`, `envSite`: the sites of the purified code state.
* `erasureCoherent Ω S`: the coherent information when the inputs of `S` are erased.
* `codeVector enc`: the purified code state of an encoder.
* `erasedState enc S`: the state of the reference and the unerased inputs.

## Main statements

* `traceEntropy_sum_isometry_conj`: entropy of an orthogonal mixture.
* `refCondEntropy_blockExt_erasureChannel`: the coherent information splits over the patterns.
* `erasureCoherent_add_le`: no-cloning between complementary patterns.
* `sum_erasureWeight_mul_le_of_pairing`: the pairing argument.
* `refCondEntropy_erasedState`, `norm_codeVector`: the purification.
* `neg_refCondEntropy_erasureChannel_le`: coherent information `≤ (1 - 2p) n log d`.
* `CapacityCode.log_le_erasureChannel`: the bound for one code.
* `IsAchievableQRate.le_erasureChannel`, `quantumCapacity_erasureChannel_le`:
  `Q(E_p) ≤ (1 - 2p) log₂ d` for `p ≤ 1/2`.
* `quantumCapacity_erasureChannel_qubit`: **`Q(E_p) = max(0, 1 - 2p)`** for qubits.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
open ConditionalMovement.QuantumSSA (traceEntropy ptrR ptrL reindexHom)
open IndependentNoise (blockExt blk)

namespace Capacity

/-! ### Entropy of an orthogonal direct sum -/

section DirectSum

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The trace form of the entropy is the von Neumann entropy. -/
theorem traceEntropy_eq_vonNeumannEntropy {A : Matrix B B ℂ} (hA : A.IsHermitian) :
    traceEntropy A = vonNeumannEntropy A hA :=
  ConditionalMovement.QuantumSSA.traceEntropy_spectral A hA

/-- **Entropy of an orthogonal mixture.** If the isometries `V s` have mutually orthogonal
ranges, then `S(∑_s w_s V_s X_s V_sᴴ) = ∑_s (w_s S(X_s) + η(w_s))` for states `X_s` and weights
`w_s ≥ 0`. -/
theorem traceEntropy_sum_isometry_conj {o : Type} [Fintype o] {c : o → Type}
    [∀ s, Fintype (c s)] [∀ s, DecidableEq (c s)] (V : ∀ s, Matrix B (c s) ℂ)
    (hV : ∀ s, (V s)ᴴ * V s = 1) (hVV : ∀ s t, s ≠ t → (V s)ᴴ * V t = 0) {w : o → ℝ}
    (hw : ∀ s, 0 ≤ w s) {X : ∀ s, Matrix (c s) (c s) ℂ} (hX : ∀ s, (X s).PosSemidef)
    (hXt : ∀ s, (X s).trace = 1) :
    traceEntropy (∑ s, w s • (V s * X s * (V s)ᴴ)) =
      ∑ s, (w s * traceEntropy (X s) + Real.negMulLog (w s)) := by
  classical
  set M : o → Matrix B B ℂ := fun s ↦ w s • (V s * X s * (V s)ᴴ) with hMdef
  have hMpsd : ∀ s, (M s).PosSemidef := fun s ↦
    ((hX s).mul_mul_conjTranspose_same (V s)).smul (hw s)
  have hA : (∑ s, M s).PosSemidef := posSemidef_sum _ fun s _ ↦ hMpsd s
  have hsum := vonNeumannEntropy_eq_sum_of_pairwise_annihilating_supports (∑ s, M s)
    hA.isHermitian M (fun s ↦ V s * (V s)ᴴ) (fun s ↦ (hMpsd s).isHermitian) rfl
    (fun s ↦ by
      constructor
      · simp only [hMdef, Matrix.mul_smul]
        congr 1
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (V s), hV s, Matrix.mul_one]
      · simp only [hMdef, Matrix.smul_mul]
        congr 1
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (V s)ᴴ, hV s, Matrix.one_mul,
          Matrix.mul_assoc])
    (fun s t hst ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V s)ᴴ, hVV s t hst, Matrix.zero_mul,
        Matrix.mul_zero])
  have h2 : traceEntropy (∑ s, M s) = ∑ s, traceEntropy (M s) := by
    rw [traceEntropy_eq_vonNeumannEntropy hA.isHermitian]
    simp_rw [traceEntropy_eq_vonNeumannEntropy (hMpsd _).isHermitian]
    convert hsum
  rw [h2]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hMdef]
  dsimp only
  rw [ConditionalMovement.QuantumSSA.traceEntropy_smul_real _
      ((hX s).mul_mul_conjTranspose_same (V s)).isHermitian,
    traceEntropy_isometry_conj (hV s) (hX s), Matrix.trace_mul_cycle, hV s, Matrix.one_mul,
    hXt s, Complex.one_re, mul_one]

end DirectSum

/-! ### The coherent information of `n` uses of the erasure channel -/

section Flags

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {R : Type} [Fintype R] [DecidableEq R]

theorem ptrR_sum {m o : Type} [Fintype o] {ι : Type} [Fintype ι]
    (A : ι → Matrix (m × o) (m × o) ℂ) : ptrR (∑ i, A i) = ∑ i, ptrR (A i) := by
  ext x y
  simp only [ConditionalMovement.QuantumSSA.ptrR, Matrix.sum_apply]
  exact Finset.sum_comm

theorem blockExt_flaggedErasure (S : Finset (Fin n))
    (τ : Matrix ((Fin n → α) × R) ((Fin n → α) × R) ℂ) :
    blockExt (flaggedErasure (α := α) S).map R τ =
      (flagEmbed S ⊗ₖ (1 : Matrix R R ℂ)) *
        blockExt (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map R τ *
        (flagEmbed S ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  have h : (flaggedErasure (α := α) S).map =
      (KrausFamily.single (flagEmbed (α := α) S)).map ∘ₗ
        (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map :=
    LinearMap.ext fun ρ ↦ by rw [flaggedErasure, KrausFamily.map_comp]; rfl
  rw [h, IndependentNoise.blockExt_comp, IndependentNoise.blockExt_kraus]
  exact Fintype.sum_unique (ι := Unit) _

theorem flagEmbed_kron_isometry (S : Finset (Fin n)) :
    (flagEmbed (α := α) S ⊗ₖ (1 : Matrix R R ℂ))ᴴ *
      (flagEmbed (α := α) S ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    conjTranspose_flagEmbed_mul_self, Matrix.one_mul, one_kronecker_one]

theorem flagEmbed_kron_orth {S T : Finset (Fin n)} (h : S ≠ T) :
    (flagEmbed (α := α) S ⊗ₖ (1 : Matrix R R ℂ))ᴴ *
      (flagEmbed (α := α) T ⊗ₖ (1 : Matrix R R ℂ)) = 0 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    conjTranspose_flagEmbed_mul_of_ne h, zero_kronecker]

/-- **The coherent information of the erasure channel splits over the erasure patterns.** For
a state `τ` of `n` inputs and a reference `R`, the conditional entropy `S(R | B)` of the output
of `E_p^{⊗n}` is the average over the erasure patterns `S` of the conditional entropy of the
reference given the unerased inputs: the flags are orthogonal, so the entropy of the output is
the entropy of the pattern plus the average entropy of the blocks, for `RB` and for `B` alike. -/
theorem refCondEntropy_blockExt_erasureChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {τ : Matrix ((Fin n → α) × R) ((Fin n → α) × R) ℂ} (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    refCondEntropy (blockExt ((erasureChannel α p).tensorPow n).map R τ) =
      ∑ S : Finset (Fin n), erasureWeight p S *
        refCondEntropy (blockExt (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map R τ) := by
  have hdec : blockExt ((erasureChannel α p).tensorPow n).map R τ =
      ∑ S : Finset (Fin n), erasureWeight p S • ((flagEmbed (α := α) S ⊗ₖ (1 : Matrix R R ℂ)) *
        blockExt (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map R τ *
        (flagEmbed (α := α) S ⊗ₖ (1 : Matrix R R ℂ))ᴴ) := by
    rw [KrausFamily.tensorPow, map_pi_erasureChannel hp hp1, IndependentNoise.blockExt_sum_map]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [IndependentNoise.blockExt_smul_map, blockExt_flaggedErasure, Complex.coe_smul]
  have hdecR : ptrR (blockExt ((erasureChannel α p).tensorPow n).map R τ) =
      ∑ S : Finset (Fin n), erasureWeight p S • (flagEmbed (α := α) S *
        ptrR (blockExt (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map R τ) *
        (flagEmbed (α := α) S)ᴴ) := by
    rw [hdec, ptrR_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [ConditionalMovement.QuantumSSA.ptrR_smul, ptrR_kron_one_conj]
  have hτS : ∀ S : Finset (Fin n),
      (blockExt (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map R τ).PosSemidef :=
    fun S ↦ IndependentNoise.posSemidef_blockExt _ hτ
  have htrS : ∀ S : Finset (Fin n),
      (blockExt (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map R τ).trace = 1 :=
    fun S ↦ by rw [trace_blockExt_of_isTP (KrausFamily.isTP_traceOut S), htr]
  have hw : ∀ S : Finset (Fin n), 0 ≤ erasureWeight p S := erasureWeight_nonneg hp hp1
  rw [refCondEntropy, hdecR, hdec,
    traceEntropy_sum_isometry_conj (c := fun S : Finset (Fin n) ↦ ({i // i ∉ S} → α) × R)
      (fun S ↦ flagEmbed (α := α) S ⊗ₖ (1 : Matrix R R ℂ)) flagEmbed_kron_isometry
      (fun S T h ↦ flagEmbed_kron_orth h) hw hτS htrS,
    traceEntropy_sum_isometry_conj (c := fun S : Finset (Fin n) ↦ ({i // i ∉ S} → α))
      (fun S ↦ flagEmbed (α := α) S) conjTranspose_flagEmbed_mul_self
      (fun S T h ↦ conjTranspose_flagEmbed_mul_of_ne h) hw
      (fun S ↦ ConditionalMovement.QuantumSSA.ptrR_posSemidef (hτS S))
      (fun S ↦ by rw [ConditionalMovement.QuantumSSA.trace_ptrR, htrS S]),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [refCondEntropy]
  ring

end Flags

/-! ### The pairing argument -/

section Pairing

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The erasure pattern with probability `p ≤ 1/2` as a two-stage experiment: first each site
is put in a set `H` with probability `2p`, then each site of `H` is erased with probability
`1/2`: `p^{|E|} (1 - p)^{n - |E|} = ∑_{H ⊇ E} p^{|H|} (1 - 2p)^{n - |H|}`. -/
theorem erasureWeight_eq_sum (p : ℝ) (E : Finset ι) :
    erasureWeight p E =
      ∑ H ∈ univ.filter (fun H : Finset ι ↦ E ⊆ H), ∏ i, (if i ∈ H then p else 1 - 2 * p) := by
  have h := sum_prod_ite_mem (fun _ : ι ↦ p) (fun i ↦ if i ∈ E then 0 else 1 - 2 * p)
  have hl : ∀ H : Finset ι, (∏ i, (if i ∈ H then p else if i ∈ E then 0 else 1 - 2 * p)) =
      if E ⊆ H then ∏ i, (if i ∈ H then p else 1 - 2 * p) else 0 := by
    intro H
    by_cases hEH : E ⊆ H
    · rw [ite_eq_left hEH]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ H
      · simp [hi]
      · simp [hi, show i ∉ E from fun h ↦ hi (hEH h)]
    · rw [ite_eq_right hEH]
      obtain ⟨i, hiE, hiH⟩ := Finset.not_subset.1 hEH
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiE, hiH])
  simp_rw [hl] at h
  rw [← Finset.sum_filter] at h
  rw [h, erasureWeight]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ E
  · simp [hi]
  · simp only [hi, ite_false]
    ring

/-- The expected number of sites outside a random set `H` containing each site with
probability `2p`: `∑_H (2p)^{|H|} (1 - 2p)^{n - |H|} |Hᶜ| = (1 - 2p) n`. -/
theorem sum_prod_mul_card_compl (p : ℝ) :
    ∑ H : Finset ι, (∏ i, (if i ∈ H then 2 * p else 1 - 2 * p)) * (#Hᶜ : ℝ) =
      (1 - 2 * p) * Fintype.card ι := by
  have hc : ∀ H : Finset ι, (#Hᶜ : ℝ) = ∑ j, if j ∈ H then 0 else 1 := by
    intro H
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.compl_eq_univ_sdiff]
  have hj : ∀ j : ι, ∑ H : Finset ι, (∏ i, (if i ∈ H then 2 * p else 1 - 2 * p)) *
      (if j ∈ H then 0 else 1) = 1 - 2 * p := by
    intro j
    have h := sum_prod_ite_mem (fun i : ι ↦ if i = j then 0 else 2 * p) (fun _ ↦ 1 - 2 * p)
    have hl : ∀ H : Finset ι, (∏ i, (if i ∈ H then 2 * p else 1 - 2 * p)) *
        (if j ∈ H then 0 else 1) =
        ∏ i, (if i ∈ H then (if i = j then 0 else 2 * p) else 1 - 2 * p) := by
      intro H
      by_cases hjH : j ∈ H
      · rw [ite_eq_left hjH, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjH])).symm
      · rw [ite_eq_right hjH, mul_one]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hiH : i ∈ H
        · have : i ≠ j := fun h ↦ hjH (h ▸ hiH)
          simp [hiH, this]
        · simp [hiH]
    simp_rw [hl, h]
    rw [Finset.prod_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
    simp
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hj]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The pairing argument** (Bennett–DiVincenzo–Smolin). Let `f` be a function of the erasure
patterns such that complementary patterns inside any set `H` satisfy
`f(E) + f(H \ E) ≤ 2 |Hᶜ| L`. Then the average of `f` over the erasure patterns with
probability `p ≤ 1/2` is at most `(1 - 2p) n L`: write the erasure of probability `p` as a set
`H` of probability `2p` erased with probability `1/2`, and pair `E` with `H \ E`. -/
theorem sum_erasureWeight_mul_le_of_pairing {p L : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2)
    (f : Finset ι → ℝ) (hf : ∀ H E : Finset ι, E ⊆ H → f E + f (H \ E) ≤ 2 * #Hᶜ * L) :
    ∑ S : Finset ι, erasureWeight p S * f S ≤ (1 - 2 * p) * Fintype.card ι * L := by
  set u : Finset ι → ℝ := fun H ↦ ∏ i, (if i ∈ H then p else 1 - 2 * p) with hu
  have hu0 : ∀ H, 0 ≤ u H := fun H ↦ Finset.prod_nonneg fun i _ ↦ by
    split_ifs <;> linarith
  -- regroup by `H`
  have hregroup : ∑ S : Finset ι, erasureWeight p S * f S =
      ∑ H : Finset ι, u H * ∑ S ∈ univ.filter (fun S : Finset ι ↦ S ⊆ H), f S := by
    simp_rw [erasureWeight_eq_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
  -- the pairing inside `H`
  have hinner : ∀ H : Finset ι,
      ∑ S ∈ univ.filter (fun S : Finset ι ↦ S ⊆ H), f S ≤ 2 ^ #H * #Hᶜ * L := by
    intro H
    have hpow : univ.filter (fun S : Finset ι ↦ S ⊆ H) = H.powerset := by
      ext S
      simp
    rw [hpow]
    have hinv : ∑ S ∈ H.powerset, f S = ∑ S ∈ H.powerset, f (H \ S) := by
      refine Finset.sum_nbij' (fun S ↦ H \ S) (fun S ↦ H \ S) ?_ ?_ ?_ ?_ ?_
      · intro S _
        simp
      · intro S _
        simp
      · intro S hS
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
      · intro S hS
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
      · intro S hS
        rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)]
    have h2 : 2 * ∑ S ∈ H.powerset, f S ≤ 2 * (2 ^ #H * #Hᶜ * L) := by
      calc 2 * ∑ S ∈ H.powerset, f S = ∑ S ∈ H.powerset, (f S + f (H \ S)) := by
            rw [Finset.sum_add_distrib, ← hinv]
            ring
        _ ≤ ∑ _S ∈ H.powerset, 2 * (#Hᶜ : ℝ) * L :=
            Finset.sum_le_sum fun S hS ↦ hf H S (Finset.mem_powerset.1 hS)
        _ = 2 * (2 ^ #H * #Hᶜ * L) := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
            push_cast
            ring
    linarith
  -- the expected size of `Hᶜ`
  have hu2 : ∀ H : Finset ι, u H * 2 ^ #H = ∏ i, (if i ∈ H then 2 * p else 1 - 2 * p) := by
    intro H
    have h2 : (2 : ℝ) ^ #H = ∏ i, (if i ∈ H then 2 else 1) := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [h2, hu, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  calc ∑ S : Finset ι, erasureWeight p S * f S
      = ∑ H : Finset ι, u H * ∑ S ∈ univ.filter (fun S : Finset ι ↦ S ⊆ H), f S := hregroup
    _ ≤ ∑ H : Finset ι, u H * (2 ^ #H * #Hᶜ * L) :=
        Finset.sum_le_sum fun H _ ↦ mul_le_mul_of_nonneg_left (hinner H) (hu0 H)
    _ = (∑ H : Finset ι, (∏ i, (if i ∈ H then 2 * p else 1 - 2 * p)) * (#Hᶜ : ℝ)) * L := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        rw [← hu2]
        ring
    _ = (1 - 2 * p) * Fintype.card ι * L := by rw [sum_prod_mul_card_compl]

end Pairing

/-! ### Entropies of the purified code state -/

section Region

variable {n : ℕ}

/-- The local dimensions of the purified code state: `d` for the `n` channel inputs, `M` for the
reference (`inr false`) and `g` for the environment of the encoder (`inr true`). -/
def siteDim (n d M g : ℕ) : Fin n ⊕ Bool → ℕ
  | .inl _ => d
  | .inr false => M
  | .inr true => g

/-- The channel inputs in a set `T`, as sites of the purified code state. -/
def dataSites (T : Finset (Fin n)) : Finset (Fin n ⊕ Bool) :=
  T.map Function.Embedding.inl

/-- The site of the reference system. -/
def refSite : Finset (Fin n ⊕ Bool) := {Sum.inr false}

/-- The site of the environment of the encoder. -/
def envSite : Finset (Fin n ⊕ Bool) := {Sum.inr true}

variable {d M g : ℕ}

/-- The coherent information `S(B) - S(RB)` of the reference and the unerased inputs `B` when the
inputs of `S` are erased, for a pure state of the inputs, the reference and the environment. -/
noncomputable def erasureCoherent (Ω : EuclideanSpace ℂ (∀ v, Fin (siteDim n d M g v)))
    (S : Finset (Fin n)) : ℝ :=
  ManyBody.regionEntropy Ω (dataSites Sᶜ) - ManyBody.regionEntropy Ω (dataSites Sᶜ ∪ refSite)

theorem card_regionConfig_dataSites (T : Finset (Fin n)) :
    Fintype.card (ManyBody.RegionConfig (fun v ↦ Fin (siteDim n d M g v)) (dataSites T)) =
      d ^ #T := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (dataSites T) (fun v ↦ siteDim n d M g v), dataSites,
    Finset.prod_map]
  simp [siteDim]

/-- **No-cloning between complementary patterns.** For erasure patterns `E ⊆ H`, the coherent
informations of the patterns `E` and `H \ E` add up to at most `2 |Hᶜ| log d`: the unerased
inputs are `X ∪ Z` and `Y ∪ Z` with `X = H \ E`, `Y = E`, `Z = Hᶜ`, and by subadditivity and
weak monotonicity (strong subadditivity for the pure state, with the encoder environment `G`),
`S(XZ) - S(RXZ) + S(YZ) - S(RYZ) ≤ 2 S(Z)`. -/
theorem erasureCoherent_add_le {Ω : EuclideanSpace ℂ (∀ v, Fin (siteDim n d M g v))}
    (hΩ : ‖Ω‖ = 1) {H E : Finset (Fin n)} (hEH : E ⊆ H) :
    erasureCoherent Ω E + erasureCoherent Ω (H \ E) ≤ 2 * #Hᶜ * Real.log d := by
  set β : Fin n ⊕ Bool → Type := fun v ↦ Fin (siteDim n d M g v)
  set X := dataSites (H \ E)
  set Y := dataSites E
  set Z := dataSites Hᶜ
  have hE : dataSites Eᶜ = X ∪ Z := by
    ext v
    rcases v with i | b
    · simp only [dataSites, X, Z, Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
        exists_eq_right, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      have := @hEH i
      tauto
    · simp [dataSites, X, Z]
  have hHE : dataSites (H \ E)ᶜ = Y ∪ Z := by
    ext v
    rcases v with i | b
    · simp only [dataSites, Y, Z, Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
        exists_eq_right, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      have := @hEH i
      tauto
    · simp [dataSites, Y, Z]
  set A := refSite ∪ Z
  have hdisj : ∀ {T T' : Finset (Fin n)}, Disjoint T T' → Disjoint (dataSites T) (dataSites T') :=
    fun h ↦ by
      rw [dataSites, dataSites]
      exact Finset.disjoint_map _ |>.2 h
  have hXZ : Disjoint X Z := hdisj (Finset.disjoint_left.2 fun i hi hc ↦
    (Finset.mem_compl.1 hc) (Finset.mem_sdiff.1 hi).1)
  have hYZ : Disjoint Y Z := hdisj (Finset.disjoint_left.2 fun i hi hc ↦
    (Finset.mem_compl.1 hc) (hEH hi))
  have hdR : ∀ T : Finset (Fin n), Disjoint (dataSites T) refSite := fun T ↦ by
    simp [dataSites, refSite]
  have hdG : ∀ T : Finset (Fin n), Disjoint (dataSites T) envSite := fun T ↦ by
    simp [dataSites, envSite]
  have hAX : Disjoint A X := Finset.disjoint_union_left.2 ⟨(hdR _).symm, hXZ.symm⟩
  have hAG : Disjoint A envSite := Finset.disjoint_union_left.2
    ⟨by simp [refSite, envSite], hdG _⟩
  have hXG : Disjoint X envSite := hdG _
  have hssa := Entropy.regionEntropy_ssa hAX hAG hXG Ω
  -- complements
  have hcY : (A ∪ (X ∪ envSite))ᶜ = Y := by
    ext v
    rcases v with i | b
    · simp only [A, X, Y, Z, dataSites, refSite, envSite, Finset.mem_compl, Finset.mem_union,
        Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right,
        Finset.mem_singleton, Finset.mem_sdiff, reduceCtorEq, false_or, or_false]
      have := @hEH i
      tauto
    · cases b <;> simp [A, X, Y, Z, dataSites, refSite, envSite]
  have hcXG : (X ∪ envSite)ᶜ = Y ∪ Z ∪ refSite := by
    ext v
    rcases v with i | b
    · simp only [X, Y, Z, dataSites, refSite, envSite, Finset.mem_compl, Finset.mem_union,
        Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right,
        Finset.mem_singleton, Finset.mem_sdiff, reduceCtorEq, or_false]
      have := @hEH i
      tauto
    · cases b <;> simp [X, Y, Z, dataSites, refSite, envSite]
  have h1 : ManyBody.regionEntropy Ω (A ∪ (X ∪ envSite)) = ManyBody.regionEntropy Ω Y := by
    rw [← hcY, ManyBody.regionEntropy_compl]
  have h2 : ManyBody.regionEntropy Ω (X ∪ envSite) =
      ManyBody.regionEntropy Ω (dataSites (H \ E)ᶜ ∪ refSite) := by
    rw [hHE, ← hcXG, ManyBody.regionEntropy_compl]
  have h3 : ManyBody.regionEntropy Ω (A ∪ X) =
      ManyBody.regionEntropy Ω (dataSites Eᶜ ∪ refSite) := by
    rw [hE]
    congr 1
    ext v
    simp only [A, Finset.mem_union]
    tauto
  rw [h1, h2, h3] at hssa
  -- subadditivity
  have hsa1 := ManyBody.regionEntropy_union_le β Ω hΩ X Z hXZ
  have hsa2 := ManyBody.regionEntropy_union_le β Ω hΩ Y Z hYZ
  have hZ : ManyBody.regionEntropy Ω Z ≤ #Hᶜ * Real.log d := by
    refine (ManyBody.regionEntropy_le_log_card β hΩ Z).trans (le_of_eq ?_)
    rw [card_regionConfig_dataSites, Nat.cast_pow, Real.log_pow]
  unfold erasureCoherent
  rw [hE, hHE] at hssa ⊢
  linarith

end Region

/-! ### The purified code state -/

section Purification

variable {n M : ℕ} {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- The entries of the encoded half of the maximally entangled state:
`(E ⊗ id)(Φ)_{(x,r),(x',r')} = (1/M) ∑_j (E_j)_{x r} (E_j)^*_{x' r'}`. -/
theorem blockExt_maxEntState_apply [NeZero M] (enc : KrausFamily (Fin M) (Fin n → α))
    (x x' : Fin n → α) (r r' : Fin M) :
    blockExt enc.map (Fin M) (maxEntState (Fin M)) (x, r) (x', r') =
      (M : ℂ)⁻¹ * ∑ j, enc.op j x r * star (enc.op j x' r') := by
  rw [IndependentNoise.blockExt_apply, blk_maxEntState, map_smul, Matrix.smul_apply,
    KrausFamily.map_matrixUnit_apply, smul_eq_mul, Fintype.card_fin]

/-- The entries of `(tr_S ⊗ id)(Y)`. -/
theorem blockExt_traceOut_apply {R : Type} (S : Finset (Fin n))
    (Y : Matrix ((Fin n → α) × R) ((Fin n → α) × R) ℂ) (z z' : {i // i ∉ S} → α) (r r' : R) :
    blockExt (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map R Y (z, r) (z', r') =
      ∑ a : {i // i ∈ S} → α, Y ((ManyBody.cutEquiv (fun _ : Fin n ↦ α) S).symm (a, z), r)
        ((ManyBody.cutEquiv (fun _ : Fin n ↦ α) S).symm (a, z'), r') := by
  rw [IndependentNoise.blockExt_apply, KrausFamily.map_traceOut_apply]
  rfl

theorem compl_dataSites_union_refSite (S : Finset (Fin n)) :
    (dataSites Sᶜ ∪ refSite)ᶜ = dataSites S ∪ envSite := by
  ext v
  rcases v with i | b
  · simp [dataSites, refSite, envSite]
  · cases b <;> simp [dataSites, refSite, envSite]

variable (enc : KrausFamily (Fin M) (Fin n → α))

/-- The local basis types of the purified code state. -/
abbrev codeSite (v : Fin n ⊕ Bool) : Type :=
  Fin (siteDim n (Fintype.card α) M (Fintype.card enc.Index) v)

/-- **The purified code state.** The encoder `E`, applied to half of the maximally entangled
state of dimension `M`, purified by the index of its Kraus operators: the vector
`M^{-1/2} ∑_{r, j, x} (E_j)_{x r} |x⟩ |r⟩ |j⟩` on the inputs, the reference and the
environment. -/
noncomputable def codeVector : EuclideanSpace ℂ (∀ v, codeSite enc v) :=
  WithLp.toLp 2 fun c ↦ (((√(M : ℝ))⁻¹ : ℝ) : ℂ) *
    enc.op ((Fintype.equivFin enc.Index).symm (c (Sum.inr true)))
      (fun i ↦ (Fintype.equivFin α).symm (c (Sum.inl i))) (c (Sum.inr false))

/-- Reading the unerased inputs and the reference off a configuration of the region
`B ∪ R`. -/
noncomputable def readRef (S : Finset (Fin n)) :
    ManyBody.RegionConfig (codeSite enc) (dataSites Sᶜ ∪ refSite) →
      ({i // i ∉ S} → α) × Fin M :=
  fun c ↦ (fun i ↦ (Fintype.equivFin α).symm
      (c ⟨Sum.inl i.val, by simp [dataSites, refSite, i.property]⟩),
    c ⟨Sum.inr false, by simp [refSite]⟩)

/-- Reading the erased inputs and the environment off a configuration of the complement of
`B ∪ R`. -/
noncomputable def readEnv (S : Finset (Fin n)) :
    ManyBody.ComplConfig (codeSite enc) (dataSites Sᶜ ∪ refSite) →
      ({i // i ∈ S} → α) × enc.Index :=
  fun y ↦ (fun i ↦ (Fintype.equivFin α).symm
      (y ⟨Sum.inl i.val, by simp [dataSites, refSite, i.property]⟩),
    (Fintype.equivFin enc.Index).symm (y ⟨Sum.inr true, by simp [dataSites, refSite]⟩))

omit [DecidableEq α] in
theorem readRef_injective (S : Finset (Fin n)) : Function.Injective (readRef enc S) := by
  intro c c' h
  funext ⟨v, hv⟩
  rcases v with i | b
  · have hi : i ∉ S := by simpa [dataSites, refSite] using hv
    exact (Fintype.equivFin α).symm.injective (congrFun (congrArg Prod.fst h) ⟨i, hi⟩)
  · cases b
    · exact congrArg Prod.snd h
    · simp [dataSites, refSite] at hv

omit [DecidableEq α] in
theorem readEnv_injective (S : Finset (Fin n)) : Function.Injective (readEnv enc S) := by
  intro y y' h
  funext ⟨v, hv⟩
  rcases v with i | b
  · have hi : i ∈ S := by simpa [dataSites, refSite] using hv
    exact (Fintype.equivFin α).symm.injective (congrFun (congrArg Prod.fst h) ⟨i, hi⟩)
  · cases b
    · simp [dataSites, refSite] at hv
    · exact (Fintype.equivFin enc.Index).symm.injective (congrArg Prod.snd h)

omit [DecidableEq α] in
theorem readRef_bijective (S : Finset (Fin n)) : Function.Bijective (readRef enc S) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨readRef_injective enc S, ?_⟩
  rw [Fintype.card_pi, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (dataSites Sᶜ ∪ refSite)
      (fun v ↦ siteDim n (Fintype.card α) M (Fintype.card enc.Index) v),
    Finset.prod_union (by simp [dataSites, refSite]), dataSites, Finset.prod_map, refSite,
    Finset.prod_singleton]
  simp [siteDim, Fintype.card_subtype_compl, Finset.card_compl]

omit [DecidableEq α] in
theorem readEnv_bijective (S : Finset (Fin n)) : Function.Bijective (readEnv enc S) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨readEnv_injective enc S, ?_⟩
  rw [Fintype.card_pi, Fintype.card_prod, Fintype.card_fun]
  simp only [Fintype.card_fin]
  rw [← Finset.prod_subtype (dataSites Sᶜ ∪ refSite)ᶜ (fun v ↦ Finset.mem_compl)
      (fun v ↦ siteDim n (Fintype.card α) M (Fintype.card enc.Index) v),
    compl_dataSites_union_refSite,
    Finset.prod_union (by simp [dataSites, envSite]), dataSites, Finset.prod_map, envSite,
    Finset.prod_singleton]
  simp [siteDim]

omit [DecidableEq α] in
/-- The amplitude of the purified code state at a configuration glued from the region `B ∪ R`
and its complement. -/
theorem codeVector_cut (S : Finset (Fin n))
    (c : ManyBody.RegionConfig (codeSite enc) (dataSites Sᶜ ∪ refSite))
    (y : ManyBody.ComplConfig (codeSite enc) (dataSites Sᶜ ∪ refSite)) :
    (codeVector enc) ((ManyBody.cutEquiv (codeSite enc) (dataSites Sᶜ ∪ refSite)).symm (c, y)) =
      (((√(M : ℝ))⁻¹ : ℝ) : ℂ) * enc.op (readEnv enc S y).2
        ((ManyBody.cutEquiv (fun _ : Fin n ↦ α) S).symm ((readEnv enc S y).1, (readRef enc S c).1))
        (readRef enc S c).2 := by
  simp only [codeVector, ManyBody.cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]
  have h1 : Sum.inr true ∉ dataSites Sᶜ ∪ refSite := by simp [dataSites, refSite]
  have h2 : Sum.inr false ∈ dataSites Sᶜ ∪ refSite := by simp [refSite]
  rw [dite_eq_right h1, dite_eq_left h2]
  congr 2
  funext i
  by_cases hi : i ∈ S
  · have h3 : Sum.inl i ∉ dataSites Sᶜ ∪ refSite := by simp [dataSites, refSite, hi]
    rw [dite_eq_right h3, ManyBody.cutEquiv_symm_apply_mem _ _ hi]
    rfl
  · have h3 : Sum.inl i ∈ dataSites Sᶜ ∪ refSite := by simp [dataSites, refSite, hi]
    rw [dite_eq_left h3, ManyBody.cutEquiv_symm_apply_not_mem _ _ hi]
    rfl

/-- The state `τ_S` of the reference and the unerased inputs, for the encoder fed half of the
maximally entangled state. -/
noncomputable def erasedState (S : Finset (Fin n)) :
    Matrix (({i // i ∉ S} → α) × Fin M) (({i // i ∉ S} → α) × Fin M) ℂ :=
  blockExt (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map (Fin M)
    (blockExt enc.map (Fin M) (maxEntState (Fin M)))

/-- **The regional state of the purified code state on `B ∪ R` is `τ_S`.** -/
theorem regionState_codeVector_apply [NeZero M] (S : Finset (Fin n))
    (c c' : ManyBody.RegionConfig (codeSite enc) (dataSites Sᶜ ∪ refSite)) :
    ManyBody.regionState (codeVector enc) (dataSites Sᶜ ∪ refSite) c c' =
      erasedState enc S (readRef enc S c) (readRef enc S c') := by
  rw [ManyBody.regionState, ManyBody.regionMatrix_apply]
  simp only [vecMulVec_apply, Pi.star_apply]
  conv_rhs => rw [← Prod.mk.eta (p := readRef enc S c), ← Prod.mk.eta (p := readRef enc S c')]
  rw [erasedState, blockExt_traceOut_apply]
  simp only [blockExt_maxEntState_apply]
  set cut := ManyBody.cutEquiv (fun _ : Fin n ↦ α) S
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hs : (((√(M : ℝ))⁻¹ : ℝ) : ℂ) * star (((√(M : ℝ))⁻¹ : ℝ) : ℂ) = (M : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hM]
    push_cast
    rfl
  rw [Fintype.sum_bijective (readEnv enc S) (readEnv_bijective enc S) _
    (fun w ↦ (M : ℂ)⁻¹ * (enc.op w.2 (cut.symm (w.1, (readRef enc S c).1)) (readRef enc S c).2 *
      star (enc.op w.2 (cut.symm (w.1, (readRef enc S c').1)) (readRef enc S c').2)))
    (fun y ↦ by
      rw [codeVector_cut enc S c y, codeVector_cut enc S c' y, star_mul', ← hs]
      ring)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]

/-- The regional states of a vector are positive semidefinite and Hermitian; the trace form of
their entropy is the regional entropy. -/
theorem traceEntropy_regionState {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (Ω : EuclideanSpace ℂ (∀ v, X v))
    (D : Finset V) :
    traceEntropy (ManyBody.regionState Ω D) = ManyBody.regionEntropy Ω D := by
  rw [traceEntropy_eq_vonNeumannEntropy (ManyBody.regionState_isHermitian D Ω),
    ManyBody.regionEntropy]

theorem erasedState_eq_reindexHom [NeZero M] (S : Finset (Fin n)) :
    erasedState enc S = reindexHom (Equiv.ofBijective (readRef enc S) (readRef_bijective enc S))
      (ManyBody.regionState (codeVector enc) (dataSites Sᶜ ∪ refSite)) := by
  set φ := Equiv.ofBijective (readRef enc S) (readRef_bijective enc S)
  ext x x'
  change _ = ManyBody.regionState (codeVector enc) (dataSites Sᶜ ∪ refSite) (φ.symm x)
    (φ.symm x')
  rw [regionState_codeVector_apply]
  change _ = erasedState enc S (φ (φ.symm x)) (φ (φ.symm x'))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem trace_erasedState [NeZero M] (henc : enc.IsTP) (S : Finset (Fin n)) :
    (erasedState enc S).trace = 1 := by
  rw [erasedState, trace_blockExt_of_isTP (KrausFamily.isTP_traceOut S),
    trace_blockExt_of_isTP henc, trace_maxEntState_fin]

omit [DecidableEq α] in
/-- The purified code state is a unit vector. -/
theorem norm_codeVector [NeZero M] (henc : enc.IsTP) : ‖codeVector enc‖ = 1 := by
  classical
  have h := ManyBody.trace_regionState (dataSites (∅ : Finset (Fin n))ᶜ ∪ refSite)
    (codeVector enc)
  rw [← ConditionalMovement.QuantumSSA.reindexHom_trace
    (Equiv.ofBijective (readRef enc ∅) (readRef_bijective enc ∅)),
    ← erasedState_eq_reindexHom, trace_erasedState enc henc] at h
  have h2 : ‖codeVector enc‖ ^ 2 = 1 := by exact_mod_cast h.symm
  have h3 : 0 ≤ ‖codeVector enc‖ := norm_nonneg _
  nlinarith [h2, h3]

/-- **`S(τ_S) = S(B ∪ R)`** for the purified code state. -/
theorem traceEntropy_erasedState [NeZero M] (S : Finset (Fin n)) :
    traceEntropy (erasedState enc S) =
      ManyBody.regionEntropy (codeVector enc) (dataSites Sᶜ ∪ refSite) := by
  rw [erasedState_eq_reindexHom, ConditionalMovement.QuantumSSA.entropy_reindexHom _
    (ManyBody.regionState_isHermitian _ _)]
  convert traceEntropy_regionState (X := codeSite enc) (codeVector enc) (dataSites Sᶜ ∪ refSite)

theorem disjoint_dataSites_refSite (T : Finset (Fin n)) : Disjoint (dataSites T) refSite := by
  simp [dataSites, refSite]

/-- Reading the unerased inputs off a configuration of the region `B`. -/
noncomputable def readData (S : Finset (Fin n)) :
    ManyBody.RegionConfig (codeSite enc) (dataSites Sᶜ) → ({i // i ∉ S} → α) :=
  fun b i ↦ (Fintype.equivFin α).symm (b ⟨Sum.inl i.val, by simp [dataSites, i.property]⟩)

/-- Reading the reference off a configuration of its site. -/
def readR : ManyBody.RegionConfig (codeSite enc) (refSite (n := n)) → Fin M :=
  fun c ↦ c ⟨Sum.inr false, by simp [refSite]⟩

omit [DecidableEq α] in
theorem readData_bijective (S : Finset (Fin n)) : Function.Bijective (readData enc S) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun b b' h ↦ ?_, ?_⟩
  · funext ⟨v, hv⟩
    rcases v with i | b
    · have hi : i ∉ S := by simpa [dataSites] using hv
      exact (Fintype.equivFin α).symm.injective (congrFun h ⟨i, hi⟩)
    · simp [dataSites] at hv
  · rw [card_regionConfig_dataSites, Fintype.card_fun]
    simp [Fintype.card_subtype_compl, Finset.card_compl]

omit [DecidableEq α] in
theorem readR_bijective : Function.Bijective (readR (n := n) enc) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun c c' h ↦ ?_, ?_⟩
  · funext ⟨v, hv⟩
    obtain rfl : v = Sum.inr false := by simpa [refSite] using hv
    exact h
  · rw [Fintype.card_pi, Fintype.card_fin, Finset.prod_coe_sort refSite
      (fun v ↦ Fintype.card (codeSite enc v)), refSite, Finset.prod_singleton]
    simp [siteDim]

omit [DecidableEq α] in
theorem readRef_regionUnionEquiv_symm (S : Finset (Fin n))
    (b : ManyBody.RegionConfig (codeSite enc) (dataSites Sᶜ))
    (c : ManyBody.RegionConfig (codeSite enc) refSite) :
    readRef enc S ((ManyBody.regionUnionEquiv (disjoint_dataSites_refSite Sᶜ)).symm (b, c)) =
      (readData enc S b, readR enc c) := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · have h1 : (Sum.inl i.val : Fin n ⊕ Bool) ∈ dataSites Sᶜ := by simp [dataSites, i.property]
    simp only [readRef, readData, ManyBody.regionUnionEquiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_left h1]
  · have h1 : (Sum.inr false : Fin n ⊕ Bool) ∉ dataSites Sᶜ := by simp [dataSites]
    simp only [readRef, readR, ManyBody.regionUnionEquiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_right h1]

/-- **`S(B) = S(tr_R τ_S)`** for the purified code state. -/
theorem traceEntropy_ptrR_erasedState [NeZero M] (S : Finset (Fin n)) :
    traceEntropy (ptrR (erasedState enc S)) =
      ManyBody.regionEntropy (codeVector enc) (dataSites Sᶜ) := by
  set φ := Equiv.ofBijective (readData enc S) (readData_bijective enc S)
  have h : ptrR (erasedState enc S) =
      reindexHom φ (ManyBody.regionState (codeVector enc) (dataSites Sᶜ)) := by
    ext z z'
    change ∑ r, erasedState enc S (z, r) (z', r) =
      ManyBody.regionState (codeVector enc) (dataSites Sᶜ) (φ.symm z) (φ.symm z')
    have hu := congrFun (congrFun (ManyBody.partialTraceRight_regionState_union
      (disjoint_dataSites_refSite Sᶜ) (codeVector enc)) (φ.symm z)) (φ.symm z')
    rw [← hu, Matrix.partialTraceRight_apply]
    simp only [Matrix.submatrix_apply, regionState_codeVector_apply,
      readRef_regionUnionEquiv_symm]
    have hz : ∀ x, readData enc S (φ.symm x) = x := fun x ↦ φ.apply_symm_apply x
    simp only [hz]
    exact (Fintype.sum_bijective (readR enc) (readR_bijective enc) _ _ fun c ↦ rfl).symm
  rw [h, ConditionalMovement.QuantumSSA.entropy_reindexHom _
    (ManyBody.regionState_isHermitian _ _)]
  convert traceEntropy_regionState (X := codeSite enc) (codeVector enc) (dataSites Sᶜ)

/-- **The conditional entropy of `τ_S` is minus the coherent information of the purified code
state.** -/
theorem refCondEntropy_erasedState [NeZero M] (S : Finset (Fin n)) :
    refCondEntropy (erasedState enc S) = -erasureCoherent (codeVector enc) S := by
  rw [refCondEntropy, traceEntropy_erasedState, traceEntropy_ptrR_erasedState, erasureCoherent]
  ring

end Purification

/-! ### The converse -/

section Converse

variable {n M : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The coherent information of `n` uses of the erasure channel is at most
`(1 - 2p) n log d`**, for `p ≤ 1/2`, when the input is an encoded half of a maximally entangled
state. -/
theorem neg_refCondEntropy_erasureChannel_le [NeZero M] {p : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2)
    {enc : KrausFamily (Fin M) (Fin n → α)} (henc : enc.IsTP) :
    -refCondEntropy (blockExt ((erasureChannel α p).tensorPow n).map (Fin M)
        (blockExt enc.map (Fin M) (maxEntState (Fin M)))) ≤
      (1 - 2 * p) * n * Real.log (Fintype.card α) := by
  have hτ : (blockExt enc.map (Fin M) (maxEntState (Fin M))).PosSemidef := by
    refine IndependentNoise.posSemidef_blockExt _ ?_
    rw [maxEntState]
    exact posSemidef_self_mul_conjTranspose _
  have htr : (blockExt enc.map (Fin M) (maxEntState (Fin M))).trace = 1 := by
    rw [trace_blockExt_of_isTP henc, trace_maxEntState_fin]
  rw [refCondEntropy_blockExt_erasureChannel hp (by linarith) hτ htr]
  have h : ∀ S : Finset (Fin n), refCondEntropy
      (blockExt (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map (Fin M)
        (blockExt enc.map (Fin M) (maxEntState (Fin M)))) = -erasureCoherent (codeVector enc) S :=
    fun S ↦ refCondEntropy_erasedState enc S
  simp_rw [h, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have hpair := sum_erasureWeight_mul_le_of_pairing hp hp2 (erasureCoherent (codeVector enc))
    (L := Real.log (Fintype.card α)) fun H E hEH ↦ erasureCoherent_add_le
      (norm_codeVector enc henc) hEH
  simpa using hpair

/-- **The converse bound for one code for the erasure channel.** A code of dimension `M` for
`n` uses of `E_p`, `p ≤ 1/2`, with entanglement fidelity `F` has
`(1 - 2 √(1 - F)) log M ≤ (1 - 2p) n log d + 3`. -/
theorem CapacityCode.log_le_erasureChannel [Nonempty α] [NeZero M] {p : ℝ} (hp : 0 ≤ p)
    (hp2 : p ≤ 1 / 2) (C : CapacityCode (erasureChannel α p) n M) :
    (1 - 2 * √(1 - C.fidelity)) * Real.log M ≤
      (1 - 2 * p) * n * Real.log (Fintype.card α) + 3 := by
  have h1 := C.log_le (isTP_erasureChannel α hp (by linarith))
  have h2 := neg_refCondEntropy_erasureChannel_le hp hp2 C.isTP_enc
  linarith

/-- **From one-code bounds to a rate bound.** Suppose that for every `ε > 0` and all large `n`
there are a dimension `M` with `log₂ M / n ≥ R - ε` and a fidelity `F ≥ 1 - ε` such that
`(1 - 2 √(1 - F)) log M ≤ n L + 3` whenever `M ≥ 1`, for a constant `L ≥ 0`. Then
`R ≤ L / log 2`. -/
theorem le_div_log_two_of_code_bound {L R : ℝ} (hL : 0 ≤ L)
    (hR : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ M : ℕ, R - ε ≤ Real.logb 2 M / n ∧
      ∃ F : ℝ, 1 - ε ≤ F ∧ (0 < M → (1 - 2 * √(1 - F)) * Real.log M ≤ n * L + 3)) :
    R ≤ L / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := L / Real.log 2 with hc
  have hc0 : 0 ≤ c := div_nonneg hL hlog2.le
  have hclog : c * Real.log 2 = L := by rw [hc, div_mul_cancel₀ _ hlog2.ne']
  by_contra hRc
  push Not at hRc
  set gap := R - c with hgap
  have hgap0 : 0 < gap := by linarith
  set s := min (1 / 4) (gap / (4 * (|R| + 1))) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs14 : s ≤ 1 / 4 := min_le_left _ _
  have hsg : s * (4 * (|R| + 1)) ≤ gap := by
    have := min_le_right (1 / 4 : ℝ) (gap / (4 * (|R| + 1)))
    rw [← hs, le_div_iff₀ (by positivity)] at this
    exact this
  set ε := s ^ 2 with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : ¬ R ≤ ε := by
    intro h
    have hR0 : 0 ≤ R := by linarith
    have : ε ≤ s := by nlinarith
    have habs : |R| = R := abs_of_nonneg hR0
    rw [habs] at hsg
    nlinarith
  obtain ⟨n₀, hn₀⟩ := hR ε hε0
  set n := n₀ + ⌈3 / (ε * Real.log 2)⌉₊ + 1 with hn
  obtain ⟨M, hrate, F, hF, hcode⟩ := hn₀ n (by omega)
  have hnpos : (0 : ℝ) < n := by positivity
  have hn3 : 3 ≤ ε * Real.log 2 * n := by
    have h1 : 3 / (ε * Real.log 2) ≤ n := by
      have := Nat.le_ceil (3 / (ε * Real.log 2))
      have : (⌈3 / (ε * Real.log 2)⌉₊ : ℝ) ≤ n := by
        rw [hn]
        push_cast
        linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp only [Nat.cast_zero, Real.logb_zero, zero_div, sub_nonpos] at hrate
    exact hsmall hrate
  · have hcode' := hcode hM
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
    have hsqrt : √(1 - F) ≤ s := by
      rw [show s = √ε by rw [hε, Real.sqrt_sq hs0.le]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlogM2 : (R - ε) * n * Real.log 2 ≤ Real.log M := by
      have h := (le_div_iff₀ hnpos).1 hrate
      rw [Real.logb, le_div_iff₀ hlog2] at h
      linarith
    have hRε : 0 < R - ε := by
      by_contra h
      push Not at h
      exact hsmall (by linarith)
    have hkey : (1 - 2 * s) * ((R - ε) * n * Real.log 2) ≤ c * n * Real.log 2 + 3 := by
      have h1 : (1 - 2 * s) * Real.log M ≤ (1 - 2 * √(1 - F)) * Real.log M := by
        gcongr
      have h2 : (1 - 2 * s) * ((R - ε) * n * Real.log 2) ≤ (1 - 2 * s) * Real.log M := by
        gcongr
        linarith
      have h3 : c * n * Real.log 2 = n * L := by
        rw [mul_right_comm, hclog]
        ring
      linarith
    have hkey2 : (1 - 2 * s) * (R - ε) ≤ c + ε := by
      have hpos : 0 < n * Real.log 2 := by positivity
      have : (1 - 2 * s) * (R - ε) * (n * Real.log 2) ≤ (c + ε) * (n * Real.log 2) := by
        nlinarith
      exact le_of_mul_le_mul_right this hpos
    have hRabs : -|R| ≤ R := neg_abs_le R
    have hss : s ^ 2 ≤ s := by nlinarith
    nlinarith [abs_nonneg R, le_abs_self R]

/-- **The converse for the erasure channel** (Bennett–DiVincenzo–Smolin 1997): for
`0 ≤ p ≤ 1/2` every achievable rate of `E_p` on a `d`-dimensional system is at most
`(1 - 2p) log₂ d`. A code of rate `R` and fidelity `1 - ε` has
`(1 - 2√ε)(R - ε) n log 2 ≤ (1 - 2p) n log d + 3`; let `n → ∞` and `ε → 0`. -/
theorem IsAchievableQRate.le_erasureChannel [Nonempty α] {p : ℝ} (hp : 0 ≤ p)
    (hp2 : p ≤ 1 / 2) {R : ℝ} (hR : IsAchievableQRate (erasureChannel α p) R) :
    R ≤ (1 - 2 * p) * Real.logb 2 (Fintype.card α) := by
  have hd1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [Real.logb, ← mul_div_assoc]
  refine le_div_log_two_of_code_bound (mul_nonneg (by linarith) (Real.log_nonneg hd1))
    fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := hR ε hε
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨M, hrate, C, hF⟩ := hn₀ n hn
  refine ⟨M, hrate, C.fidelity, hF, fun hM => ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  linarith [C.log_le_erasureChannel hp hp2]

/-- **The quantum capacity of the erasure channel is at most `(1 - 2p) log₂ d`** for
`p ≤ 1/2`. -/
theorem quantumCapacity_erasureChannel_le [Nonempty α] {p : ℝ} (hp : 0 ≤ p)
    (hp2 : p ≤ 1 / 2) :
    quantumCapacity (erasureChannel α p) ≤ (1 - 2 * p) * Real.logb 2 (Fintype.card α) :=
  csSup_le ⟨0, isAchievableQRate_zero (isTP_erasureChannel α hp (by linarith))⟩
    fun _ hR ↦ hR.le_erasureChannel hp hp2

end Converse

/-! ### The quantum capacity of the qubit erasure channel -/

/-- **The quantum capacity of the qubit erasure channel** (Bennett–DiVincenzo–Smolin 1997;
Gottesman, Chapter 19): `Q(E_p) = max(0, 1 - 2p)` for `0 ≤ p ≤ 1`. Achievability is
`one_sub_two_mul_le_quantumCapacity_erasureChannel` (random stabilizer codes), the converse for
`p ≤ 1/2` is `quantumCapacity_erasureChannel_le` (coherent information and no-cloning between
complementary erasure patterns), and for `p ≥ 1/2` the capacity vanishes by no-cloning
(`quantumCapacity_erasureChannel_eq_zero`). -/
theorem quantumCapacity_erasureChannel_qubit {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    quantumCapacity (erasureChannel F2 p) = max 0 (1 - 2 * p) := by
  by_cases h : p ≤ 1 / 2
  · rw [max_eq_right (by linarith)]
    refine le_antisymm ?_ (one_sub_two_mul_le_quantumCapacity_erasureChannel hp hp1)
    have := quantumCapacity_erasureChannel_le (α := F2) hp h
    rwa [ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at this
  · push Not at h
    rw [max_eq_left (by linarith), quantumCapacity_erasureChannel_eq_zero h.le hp1]

end Capacity
