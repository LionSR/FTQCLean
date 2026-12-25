/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.NoCloningCapacity
import FTQCLean.Quantum.Code.InfoTheoretic

/-!
# Codes for the erasure channel from erasure-correcting codes

The erasure channel `E_p` (`erasureChannel`) keeps its input with probability `1 - p` and
replaces it by the flag state `none` with probability `p`. Since the receiver sees the flags,
`n` uses of `E_p` are a mixture of *known* erasure patterns: with probability
`p^{|S|} (1 - p)^{n - |S|}` the sites of `S` are traced out and flagged,

  `E_p^{⊗n}(ρ) = ∑_S p^{|S|} (1 - p)^{n - |S|} V_S (tr_S ρ) V_Sᴴ`

(`map_pi_erasureChannel`), where `V_S` places the flags on `S` (`flagEmbed`). The blocks
`V_S V_Sᴴ` are orthogonal and sum to the identity (`sum_flagEmbed_mul_conjTranspose`), so a
decoder can read the pattern `S` and then apply a recovery for the erasure of `S`
(`flagDecoder`, `map_flagDecoder_flaggedErasure`).

A code `Q` corrects the erasure of `S` exactly when it detects every operator supported on `S`
(Gottesman, Proposition 2.12; `QCode.exists_recovery_traceOut_iff_detects`). Since the
entanglement fidelity is linear in the channel (`entFidelity_sum_smul`) and nonnegative, the
resulting code for the capacity problem has

  `F_e ≥ ∑_{S : Q detects the operators on S} p^{|S|} (1 - p)^{n - |S|}`

(`exists_capacityCode_erasureChannel`): a code that corrects a random erasure pattern with
high probability gives a good code for `n` uses of the erasure channel, for any local
dimension. The random-coding argument for stabilizer codes and the capacity statement are in
`FTQCLean.Quantum.Channel.ErasureCapacity`.

Sources: C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, *Capacities of quantum erasure
channels*, Phys. Rev. Lett. 78 (1997) 3217; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (2026 draft), Proposition 2.12, Theorem 9.5 and Chapter 19.

## Main definitions

* `erasureWeight p S`: the probability `p^{|S|} (1 - p)^{n - |S|}` of the erasure pattern `S`.
* `flagConfig S z`, `flagEmbed S`: the flagged output configurations and the flag isometry.
* `flaggedErasure S`: the channel `ρ ↦ V_S (tr_S ρ) V_Sᴴ`.
* `flagDecoder D`: the decoder applying the recovery `D S` on the pattern `S`.

## Main statements

* `sum_erasureWeight`, `erasureWeight_eq`: the patterns form a probability distribution.
* `map_pi_erasureChannel`: `n` uses of `E_p` as a mixture of flagged erasure patterns.
* `isTP_flagDecoder`, `map_flagDecoder_flaggedErasure`: the flag decoder.
* `entFidelity_sum_smul`: linearity of the entanglement fidelity.
* `exists_capacityCode_erasureChannel`: the fidelity of the induced code is at least the
  probability of the correctable erasure patterns.
-/

open Matrix Finset

namespace Capacity

/-! ### Products of two-term sums -/

/-- Expanding a product of two-term sums over the subsets of the index set:
`∏ i, (f i + g i) = ∑ S, ∏ i, (if i ∈ S then f i else g i)`. -/
theorem sum_prod_ite_mem {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (f g : ι → R) :
    ∑ S : Finset ι, ∏ i, (if i ∈ S then f i else g i) = ∏ i, (f i + g i) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h := Finset.prod_piecewise univ S f g
  rw [Finset.univ_inter] at h
  rw [← h]
  rfl

/-! ### Erasure patterns -/

section Pattern

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The probability `p^{|S|} (1 - p)^{n - |S|}` that `n` independent erasures with
probability `p` erase exactly the sites of `S`, written as a product over the sites. -/
noncomputable def erasureWeight (p : ℝ) (S : Finset ι) : ℝ :=
  ∏ i, if i ∈ S then p else 1 - p

theorem erasureWeight_eq (p : ℝ) (S : Finset ι) :
    erasureWeight p S = p ^ S.card * (1 - p) ^ (Fintype.card ι - S.card) := by
  rw [erasureWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.card_sdiff_of_subset S.subset_univ, Finset.card_univ]

theorem erasureWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) :
    0 ≤ erasureWeight p S :=
  Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith

/-- The erasure patterns form a probability distribution. -/
theorem sum_erasureWeight (p : ℝ) : ∑ S : Finset ι, erasureWeight p S = 1 := by
  simp only [erasureWeight]
  rw [sum_prod_ite_mem (fun _ ↦ p) (fun _ ↦ 1 - p)]
  simp

end Pattern

/-! ### Flagged configurations -/

section Flag

variable {ι : Type} [DecidableEq ι] {α : Type}

/-- The configuration of `n` erasure-channel outputs in which the sites of `S` carry the
erasure flag `none` and the other sites carry the configuration `z`. -/
def flagConfig (S : Finset ι) (z : {i // i ∉ S} → α) : ι → Option α :=
  fun i ↦ if h : i ∈ S then none else some (z ⟨i, h⟩)

theorem flagConfig_eq_none_iff {S : Finset ι} {z : {i // i ∉ S} → α} {i : ι} :
    flagConfig S z i = none ↔ i ∈ S := by
  unfold flagConfig
  split_ifs with h <;> simp [h]

/-- The flags of a flagged configuration show the erased sites. -/
theorem eq_of_flagConfig_eq {S T : Finset ι} {z : {i // i ∉ S} → α} {w : {i // i ∉ T} → α}
    (h : flagConfig S z = flagConfig T w) : S = T := by
  ext i
  rw [← flagConfig_eq_none_iff (z := z), ← flagConfig_eq_none_iff (z := w), h]

theorem flagConfig_injective (S : Finset ι) :
    Function.Injective (flagConfig (α := α) S) := by
  intro z w h
  funext ⟨i, hi⟩
  have := congrFun h i
  simpa [flagConfig, hi] using this

variable [Fintype ι]

/-- The set of flagged sites of an output configuration. -/
def flagSet (y : ι → Option α) : Finset ι :=
  univ.filter fun i ↦ y i = none

/-- The unflagged values of an output configuration. -/
def flagValues (y : ι → Option α) : {i // i ∉ flagSet y} → α :=
  fun i ↦ (y i).get (Option.isSome_iff_ne_none.2 (by simpa [flagSet] using i.property))

/-- Every output configuration is flagged, on its set of flags. -/
theorem flagConfig_flagValues (y : ι → Option α) :
    flagConfig (flagSet y) (flagValues y) = y := by
  funext i
  unfold flagConfig flagValues
  split_ifs with h
  · exact ((Finset.mem_filter.1 h).2).symm
  · simp

variable [DecidableEq α]

/-- The isometry from the unflagged sites into the outputs of the erasure channels, placing
the flags on the sites of `S`: `|z⟩ ↦ |flagConfig S z⟩`. -/
def flagEmbed (S : Finset ι) : Matrix (ι → Option α) ({i // i ∉ S} → α) ℂ :=
  Matrix.of fun y z ↦ if y = flagConfig S z then 1 else 0

theorem flagEmbed_apply (S : Finset ι) (y : ι → Option α) (z : {i // i ∉ S} → α) :
    flagEmbed S y z = if y = flagConfig S z then 1 else 0 :=
  rfl

variable [Fintype α]

theorem conjTranspose_flagEmbed_mul_self (S : Finset ι) :
    (flagEmbed (α := α) S)ᴴ * flagEmbed (α := α) S = 1 := by
  ext z w
  simp only [Matrix.mul_apply, conjTranspose_apply, flagEmbed_apply, Matrix.one_apply]
  simp only [KrausFamily.star_ite_one_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases h : z = w
  · subst h; simp
  · simp [h, (flagConfig_injective S).ne h]

theorem conjTranspose_flagEmbed_mul_of_ne {S T : Finset ι} (h : S ≠ T) :
    (flagEmbed (α := α) S)ᴴ * flagEmbed (α := α) T = 0 := by
  ext z w
  simp only [Matrix.mul_apply, conjTranspose_apply, flagEmbed_apply, Matrix.zero_apply]
  simp only [KrausFamily.star_ite_one_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact ite_eq_right_iff.2 fun h' ↦ absurd (eq_of_flagConfig_eq h') h

/-- The flagged blocks exhaust the outputs: `∑_S V_S V_Sᴴ = 1`. -/
theorem sum_flagEmbed_mul_conjTranspose :
    ∑ S : Finset ι, flagEmbed (α := α) S * (flagEmbed S)ᴴ = 1 := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, flagEmbed_apply,
    Matrix.one_apply, KrausFamily.star_ite_one_zero, mul_ite, mul_one, mul_zero]
  have key : ∀ S : Finset ι, ∀ z : {i // i ∉ S} → α,
      (if y' = flagConfig S z then (if y = flagConfig S z then (1 : ℂ) else 0) else 0) =
        if y = y' then (if y = flagConfig S z then 1 else 0) else 0 := by
    intro S z
    by_cases h1 : y = flagConfig S z <;> by_cases h2 : y' = flagConfig S z
    · simp [h1, h2]
    · have : flagConfig S z ≠ y' := fun h ↦ h2 h.symm
      simp [h1, h2, this]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [key]
  by_cases hyy : y = y'
  · simp only [hyy, ite_true]
    rw [Finset.sum_eq_single (flagSet y')]
    · rw [Finset.sum_eq_single (flagValues y')]
      · simp [flagConfig_flagValues]
      · intro z _ hz
        refine ite_eq_right_iff.2 fun h ↦ absurd ?_ hz
        apply flagConfig_injective (flagSet y')
        rw [← h, flagConfig_flagValues]
      · simp
    · intro S _ hS
      refine Finset.sum_eq_zero fun z _ ↦ ite_eq_right_iff.2 fun h ↦ absurd ?_ hS
      exact eq_of_flagConfig_eq (h.symm.trans (flagConfig_flagValues y').symm)
    · simp
  · simp [hyy]

end Flag

/-! ### `n` uses of the erasure channel -/

section Decomposition

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α]

/-- The entries of the erasure channel on a matrix unit: `E_p(|a⟩⟨a'|)` is
`(1 - p) |a⟩⟨a'| + p δ_{a a'} |flag⟩⟨flag|`. -/
theorem erasureChannel_map_single_apply {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (a a' : α)
    (b b' : Option α) :
    (erasureChannel α p).map (Matrix.single a a' 1) b b' =
      (p : ℂ) * (if a = a' ∧ b = none ∧ b' = none then 1 else 0) +
        ((1 - p : ℝ) : ℂ) * (if b = some a ∧ b' = some a' then 1 else 0) := by
  have h1 : (someIncl α * Matrix.single a a' (1 : ℂ) * (someIncl α)ᴴ) b b' =
      if b = some a ∧ b' = some a' then 1 else 0 := by
    have : someIncl α * Matrix.single a a' (1 : ℂ) * (someIncl α)ᴴ =
        Matrix.single (some a) (some a') 1 := by
      ext c c'
      rcases c with _ | c <;> rcases c' with _ | c' <;>
        simp [someIncl, Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, ite_and,
          Finset.sum_ite_eq, eq_comm]
      split_ifs <;> rfl
    rw [this, Matrix.single_apply]
    simp only [eq_comm]
  have h2 : (Matrix.single a a' (1 : ℂ)).trace = if a = a' then 1 else 0 := by
    by_cases h : a = a'
    · subst h; simp
    · simp [h, Matrix.trace]
  rw [map_erasureChannel hp hp1, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, h1, h2, add_comm, Matrix.single_apply]
  congr 1
  by_cases h : a = a' <;> by_cases hb : b = none <;> by_cases hb' : b' = none <;>
    simp [h, hb, hb', eq_comm]

/-- The erasure of the sites of `S` on a matrix unit `|x⟩⟨x'|`: the matrix unit of the
unerased parts, when `x` and `x'` agree on `S`. -/
theorem traceOut_single (S : Finset ι) (x x' : ι → α) :
    (KrausFamily.traceOut (X := fun _ : ι ↦ α) S).map (Matrix.single x x' 1) =
      if (ManyBody.cutEquiv (fun _ : ι ↦ α) S x).1 = (ManyBody.cutEquiv (fun _ : ι ↦ α) S x').1 then
        Matrix.single (ManyBody.cutEquiv (fun _ : ι ↦ α) S x).2
          (ManyBody.cutEquiv (fun _ : ι ↦ α) S x').2 1 else 0 := by
  ext z z'
  rw [KrausFamily.map_traceOut_apply]
  simp only [Matrix.single_apply, Equiv.eq_symm_apply, Prod.ext_iff]
  set c := ManyBody.cutEquiv (fun _ : ι ↦ α) S x
  set c' := ManyBody.cutEquiv (fun _ : ι ↦ α) S x'
  rw [Finset.sum_eq_single c.1 (fun a _ ha ↦ by simp [Ne.symm ha]) (by simp)]
  by_cases h : c.1 = c'.1
  · simp [h, Matrix.single_apply, eq_comm]
  · simp [h, Ne.symm h]

/-- Conjugating a matrix unit by the flag isometry. -/
theorem flagEmbed_mul_single_mul (S : Finset ι) (z z' : {i // i ∉ S} → α) :
    flagEmbed (α := α) S * Matrix.single z z' (1 : ℂ) * (flagEmbed (α := α) S)ᴴ =
      Matrix.single (flagConfig S z) (flagConfig S z') 1 := by
  ext y y'
  simp only [Matrix.mul_apply, flagEmbed_apply, Matrix.single_apply, conjTranspose_apply,
    KrausFamily.star_ite_one_zero, ite_and, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single z' (fun w _ hw ↦ by simp [Ne.symm hw]) (by simp)]
  by_cases h1 : y = flagConfig S z <;> by_cases h2 : y' = flagConfig S z' <;>
    simp [h1, h2, eq_comm]

omit [Fintype α] in
/-- The site factors of `n` erasure channels on a matrix unit, collected over the erasure
pattern `S`. -/
theorem prod_erasure_factor (p : ℝ) (S : Finset ι) (x x' : ι → α) (y y' : ι → Option α) :
    (∏ i, if i ∈ S then (p : ℂ) * (if x i = x' i ∧ y i = none ∧ y' i = none then 1 else 0)
      else ((1 - p : ℝ) : ℂ) * (if y i = some (x i) ∧ y' i = some (x' i) then 1 else 0)) =
      (erasureWeight p S : ℂ) *
        (if (ManyBody.cutEquiv (fun _ : ι ↦ α) S x).1 = (ManyBody.cutEquiv (fun _ : ι ↦ α) S x').1 ∧
          flagConfig S (ManyBody.cutEquiv (fun _ : ι ↦ α) S x).2 = y ∧
          flagConfig S (ManyBody.cutEquiv (fun _ : ι ↦ α) S x').2 = y' then 1 else 0) := by
  set g : ι → ℂ := fun i ↦ if i ∈ S then
    (if x i = x' i ∧ y i = none ∧ y' i = none then 1 else 0)
    else (if y i = some (x i) ∧ y' i = some (x' i) then 1 else 0) with hg
  have hind : (if (ManyBody.cutEquiv (fun _ : ι ↦ α) S x).1 = (ManyBody.cutEquiv (fun _ : ι ↦ α) S
      x').1 ∧
      flagConfig S (ManyBody.cutEquiv (fun _ : ι ↦ α) S x).2 = y ∧
      flagConfig S (ManyBody.cutEquiv (fun _ : ι ↦ α) S x').2 = y' then (1 : ℂ) else 0) =
      ∏ i, g i := by
    have hC : ((ManyBody.cutEquiv (fun _ : ι ↦ α) S x).1 = (ManyBody.cutEquiv (fun _ : ι ↦ α) S
        x').1 ∧
        flagConfig S (ManyBody.cutEquiv (fun _ : ι ↦ α) S x).2 = y ∧
        flagConfig S (ManyBody.cutEquiv (fun _ : ι ↦ α) S x').2 = y') ↔
        ∀ i, (i ∈ S → x i = x' i ∧ y i = none ∧ y' i = none) ∧
          (i ∉ S → y i = some (x i) ∧ y' i = some (x' i)) := by
      simp only [funext_iff, Subtype.forall, Equiv.piEquivPiSubtypeProd_apply, flagConfig]
      constructor
      · rintro ⟨h1, h2, h3⟩ i
        refine ⟨fun hi ↦ ⟨h1 i hi, ?_, ?_⟩, fun hi ↦ ⟨?_, ?_⟩⟩
        · simpa [hi] using (h2 i).symm
        · simpa [hi] using (h3 i).symm
        · simpa [hi] using (h2 i).symm
        · simpa [hi] using (h3 i).symm
      · intro h
        refine ⟨fun i hi ↦ ((h i).1 hi).1, fun i ↦ ?_, fun i ↦ ?_⟩
        · by_cases hi : i ∈ S
          · simp [hi, ((h i).1 hi).2.1]
          · simp [hi, ((h i).2 hi).1]
        · by_cases hi : i ∈ S
          · simp [hi, ((h i).1 hi).2.2]
          · simp [hi, ((h i).2 hi).2]
    by_cases hc : ∀ i, (i ∈ S → x i = x' i ∧ y i = none ∧ y' i = none) ∧
        (i ∉ S → y i = some (x i) ∧ y' i = some (x' i))
    · rw [ite_eq_left (hC.2 hc)]
      refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
      by_cases hi : i ∈ S
      · simp [hg, hi, (hc i).1 hi]
      · simp [hg, hi, (hc i).2 hi]
    · rw [ite_eq_right (fun h ↦ hc (hC.1 h))]
      obtain ⟨i, hi⟩ := not_forall.1 hc
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      by_cases hiS : i ∈ S
      · have h : ¬ (x i = x' i ∧ y i = none ∧ y' i = none) :=
          fun h ↦ hi ⟨fun _ ↦ h, fun h' ↦ absurd hiS h'⟩
        simp only [hg, hiS, h, ite_true, ite_false]
      · have h : ¬ (y i = some (x i) ∧ y' i = some (x' i)) :=
          fun h ↦ hi ⟨fun h' ↦ absurd h' hiS, fun _ ↦ h⟩
        simp only [hg, hiS, h, ite_false]
  rw [hind, erasureWeight, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hg, hi]

/-- The erasure of the sites of `S`, followed by the flags on `S`: the channel
`ρ ↦ V_S (tr_S ρ) V_Sᴴ`. -/
def flaggedErasure (S : Finset ι) : KrausFamily (ι → α) (ι → Option α) :=
  (KrausFamily.single (flagEmbed (α := α) S)).comp (KrausFamily.traceOut (X := fun _ : ι ↦ α) S)

theorem map_flaggedErasure (S : Finset ι) (ρ : Matrix (ι → α) (ι → α) ℂ) :
    (flaggedErasure S).map ρ =
      flagEmbed S * (KrausFamily.traceOut (X := fun _ : ι ↦ α) S).map ρ * (flagEmbed S)ᴴ := by
  rw [flaggedErasure, KrausFamily.map_comp, KrausFamily.map_single]

/-- **`n` uses of the erasure channel as a mixture of flagged erasure patterns**: the channel
`E_p^{⊗n}` erases the sites of `S` with probability `p^{|S|} (1 - p)^{n - |S|}`, traces them
out, and marks them with the flag:
`E_p^{⊗n}(ρ) = ∑_S p^{|S|} (1 - p)^{n - |S|} V_S (tr_S ρ) V_Sᴴ`. -/
theorem map_pi_erasureChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (ManyBody.prodFamily fun _ : ι ↦ erasureChannel α p).map =
      ∑ S : Finset ι, (erasureWeight p S : ℂ) • (flaggedErasure (α := α) S).map := by
  refine IndependentNoise.linearMap_ext_single fun x x' ↦ ?_
  have hL : (ManyBody.prodFamily fun _ : ι ↦ erasureChannel α p).map (Matrix.single x x' 1) =
      piKronecker fun i ↦ (erasureChannel α p).map (Matrix.single (x i) (x' i) 1) := by
    rw [Matrix.single_eq_piKronecker, ManyBody.map_prodFamily_piKronecker]
  rw [hL]
  ext y y'
  simp only [piKronecker_apply, erasureChannel_map_single_apply hp hp1, LinearMap.sum_apply,
    LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_flaggedErasure, traceOut_single]
  rw [← sum_prod_ite_mem]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [prod_erasure_factor]
  congr 1
  by_cases h : (ManyBody.cutEquiv (fun _ : ι ↦ α) S x).1 = (ManyBody.cutEquiv (fun _ : ι ↦ α) S
      x').1
  · rw [ite_eq_left h, flagEmbed_mul_single_mul, Matrix.single_apply]
    simp only [h, true_and]
  · rw [ite_eq_right h, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    exact ite_eq_right fun h' ↦ h h'.1

end Decomposition

/-! ### Decoding by the flags -/

section Decoder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α]
  {k : Type}

/-- The decoder that reads the erasure flags and applies, for the erasure pattern `S`, the
channel `D S` to the unerased sites: Kraus operators `D_{S, a} V_Sᴴ`. -/
def flagDecoder (D : ∀ S : Finset ι, KrausFamily ({i // i ∉ S} → α) k) :
    KrausFamily (ι → Option α) k :=
  ⟨Σ S : Finset ι, (D S).Index, fun j ↦ (D j.1).op j.2 * (flagEmbed j.1)ᴴ⟩

/-- The flag decoder is a quantum channel when the recoveries are. -/
theorem isTP_flagDecoder [Fintype k] {D : ∀ S : Finset ι, KrausFamily ({i // i ∉ S} → α) k}
    (hD : ∀ S, (D S).IsTP) : (flagDecoder D).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ j : Σ S : Finset ι, (D S).Index,
    ((D j.1).op j.2 * (flagEmbed j.1)ᴴ)ᴴ * ((D j.1).op j.2 * (flagEmbed j.1)ᴴ) = 1
  rw [Fintype.sum_sigma]
  have h : ∀ S : Finset ι, ∑ a : (D S).Index,
      ((D S).op a * (flagEmbed S)ᴴ)ᴴ * ((D S).op a * (flagEmbed S)ᴴ) =
        flagEmbed (α := α) S * (flagEmbed S)ᴴ := by
    intro S
    have hS : ∑ a, ((D S).op a)ᴴ * (D S).op a = 1 := hD S
    calc ∑ a : (D S).Index, ((D S).op a * (flagEmbed S)ᴴ)ᴴ * ((D S).op a * (flagEmbed S)ᴴ)
        = ∑ a, flagEmbed S * (((D S).op a)ᴴ * (D S).op a) * (flagEmbed S)ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = flagEmbed S * (∑ a, ((D S).op a)ᴴ * (D S).op a) * (flagEmbed S)ᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = _ := by rw [hS, Matrix.mul_one]
  rw [Finset.sum_congr rfl fun S _ ↦ h S, sum_flagEmbed_mul_conjTranspose]

/-- On the block of the erasure pattern `S`, the flag decoder applies `D S`. -/
theorem map_flagDecoder_flaggedErasure (D : ∀ S : Finset ι, KrausFamily ({i // i ∉ S} → α) k)
    (S : Finset ι) (ρ : Matrix (ι → α) (ι → α) ℂ) :
    (flagDecoder D).map ((flaggedErasure S).map ρ) =
      (D S).map ((KrausFamily.traceOut (X := fun _ : ι ↦ α) S).map ρ) := by
  rw [map_flaggedErasure, KrausFamily.map_apply, KrausFamily.map_apply]
  change ∑ j : Σ T : Finset ι, (D T).Index, (D j.1).op j.2 * (flagEmbed j.1)ᴴ * _ *
    ((D j.1).op j.2 * (flagEmbed j.1)ᴴ)ᴴ = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single S]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (flagEmbed S)ᴴ (flagEmbed S), conjTranspose_flagEmbed_mul_self,
      Matrix.one_mul]
  · intro T _ hT
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (flagEmbed T)ᴴ (flagEmbed S),
      conjTranspose_flagEmbed_mul_of_ne hT, Matrix.zero_mul, Matrix.mul_zero]
  · simp

end Decoder

/-! ### Codes for the erasure channel -/

section Code

/-- The entanglement fidelity is linear: `F_e(∑_j c_j Λ_j) = ∑_j c_j F_e(Λ_j)` for real
weights `c_j`. -/
theorem entFidelity_sum_smul {k : Type} [Fintype k] [DecidableEq k] {κ : Type} (s : Finset κ)
    (c : κ → ℝ) (Λ : κ → (Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ)) :
    entFidelity (∑ j ∈ s, (c j : ℂ) • Λ j) = ∑ j ∈ s, c j * entFidelity (Λ j) := by
  unfold entFidelity
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have h : ∑ x, ∑ x', ∑ j ∈ s, (c j : ℂ) * Λ j (Matrix.single x x' 1) x x' =
      ∑ j ∈ s, (c j : ℂ) * ∑ x, ∑ x', Λ j (Matrix.single x x' 1) x x' := by
    calc ∑ x, ∑ x', ∑ j ∈ s, (c j : ℂ) * Λ j (Matrix.single x x' 1) x x'
        = ∑ x, ∑ j ∈ s, ∑ x', (c j : ℂ) * Λ j (Matrix.single x x' 1) x x' :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ j ∈ s, ∑ x, ∑ x', (c j : ℂ) * Λ j (Matrix.single x x' 1) x x' := Finset.sum_comm
      _ = _ := by simp_rw [Finset.mul_sum]
  rw [h, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_ofReal_mul, mul_div_assoc]

variable {α : Type} [Fintype α] [DecidableEq α]

open scoped Classical in
/-- **Codes for the erasure channel from erasure-correcting codes.** Let `Q` be a code on `n`
sites with an encoder of dimension `M`. Encode with `U`, send through `n` uses of the erasure
channel `E_p`, read the flags and, for an erasure pattern `S` such that `Q` detects every
operator supported on `S`, apply a recovery that restores the code from the sites outside
`S` (Gottesman, Proposition 2.12 and Theorem 9.5). The entanglement fidelity of this code is
at least the probability of the correctable patterns:
`F_e ≥ ∑_{S correctable} p^{|S|} (1 - p)^{n - |S|}`. -/
theorem exists_capacityCode_erasureChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {n M : ℕ}
    [NeZero M] {Q : QCode (Fin n → α)} (U : Encoder Q (Fin M)) :
    ∃ C : CapacityCode (erasureChannel α p) n M,
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦
          QCode.Detects Q (ManyBody.supportedOperators (fun _ : Fin n ↦ α) S)),
        erasureWeight p S ≤ C.fidelity := by
  have hrec : ∀ S : Finset (Fin n), ∃ D : KrausFamily ({i // i ∉ S} → α) (Fin M), D.IsTP ∧
      (QCode.Detects Q (ManyBody.supportedOperators (fun _ : Fin n ↦ α) S) →
        ∀ ρ, D.map ((KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map
          (U.toMatrix * ρ * U.toMatrixᴴ)) = ρ) := by
    intro S
    by_cases h : QCode.Detects Q (ManyBody.supportedOperators (fun _ : Fin n ↦ α) S)
    · obtain ⟨D, hD, hDr⟩ := (QCode.exists_recovery_traceOut_iff_detects U S).2 h
      exact ⟨D, hD, fun _ ↦ hDr⟩
    · exact ⟨(prepareFin 0).comp (discardFin _), (isTP_prepareFin _).comp (isTP_discardFin _),
        fun h' ↦ absurd h' h⟩
  choose D hD hDr using hrec
  let enc : KrausFamily (Fin M) (Fin n → α) := KrausFamily.single U.toMatrix
  have henc : enc.IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, U.isometry]
  let C : CapacityCode (erasureChannel α p) n M := ⟨enc, flagDecoder D, henc, isTP_flagDecoder hD⟩
  refine ⟨C, ?_⟩
  set Λ : Finset (Fin n) → (Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) :=
    fun S ↦ (D S).map ∘ₗ (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S).map ∘ₗ enc.map
    with hΛ
  have hch : C.channel = ∑ S, (erasureWeight p S : ℂ) • Λ S := by
    refine LinearMap.ext fun ρ ↦ ?_
    change (flagDecoder D).map ((ManyBody.prodFamily fun _ : Fin n ↦ erasureChannel α p).map
      (enc.map ρ)) = _
    rw [map_pi_erasureChannel hp hp1]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      map_flagDecoder_flaggedErasure, hΛ, LinearMap.comp_apply]
  have hgood : ∀ S, QCode.Detects Q (ManyBody.supportedOperators (fun _ : Fin n ↦ α) S) →
      entFidelity (Λ S) = 1 := by
    intro S hS
    have : Λ S = LinearMap.id := LinearMap.ext fun ρ ↦ by
      simp only [hΛ, LinearMap.comp_apply, enc, KrausFamily.map_single, LinearMap.id_apply]
      exact hDr S hS ρ
    rw [this, entFidelity_id]
  have hnonneg : ∀ S, 0 ≤ entFidelity (Λ S) := by
    intro S
    have : Λ S = (((D S).comp (KrausFamily.traceOut (X := fun _ : Fin n ↦ α) S)).comp enc).map :=
      LinearMap.ext fun ρ ↦ by
        simp only [hΛ, LinearMap.comp_apply, KrausFamily.map_comp]
    rw [this]
    exact entFidelity_map_nonneg _
  rw [CapacityCode.fidelity, hch, entFidelity_sum_smul,
    ← Finset.sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) ↦
      QCode.Detects Q (ManyBody.supportedOperators (fun _ : Fin n ↦ α) S))]
  have h1 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦
      QCode.Detects Q (ManyBody.supportedOperators (fun _ : Fin n ↦ α) S)),
        erasureWeight p S * entFidelity (Λ S) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦
        QCode.Detects Q (ManyBody.supportedOperators (fun _ : Fin n ↦ α) S)), erasureWeight p S :=
    Finset.sum_congr rfl fun S hS ↦ by rw [hgood S (Finset.mem_filter.1 hS).2, mul_one]
  have h2 : 0 ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦
      ¬ QCode.Detects Q (ManyBody.supportedOperators (fun _ : Fin n ↦ α) S)),
        erasureWeight p S * entFidelity (Λ S) :=
    Finset.sum_nonneg fun S _ ↦ mul_nonneg (erasureWeight_nonneg hp hp1 S) (hnonneg S)
  linarith

end Code

end Capacity
