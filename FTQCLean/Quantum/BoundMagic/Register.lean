/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Tensor
import Mathlib.Analysis.Matrix.PosDef

/-!
# Discarding and measuring qubits keeps a state in `B`

Theorem 1 (iv) and (v) of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872), for a register `κ` of
any number of qubits split off the register `ι`.

* (v) Measuring the register `κ` in the computational basis with outcome `s` maps `ρ ∈ B` to a
  nonnegative multiple of an element of `B`: both the reduced state `⟨s|ρ|s⟩` on `ι` and the
  post-measurement state `⟨s|ρ|s⟩ ⊗ |s⟩⟨s|` on `ι ⊕ κ`.
* (iv) Discarding the register `κ`: `Tr_κ ρ ∈ B_ι`.

The paper states (v) for a single qubit after a Clifford reduction of an arbitrary Pauli
measurement to a `Z` measurement; the computational-basis measurement is the one in the paper's
definition of stabilizer operations, and Clifford unitaries are covered by Theorem 1 (ii).

The proof follows the paper. A Pauli `σ_v ⊗ σ_w` maps `|a, t⟩` to a phase times
`σ_v|a⟩ ⊗ |t + x_w⟩`, so `⟨s|E(ω)|s⟩ = ∑_t E_{s,t}(⟨t|ω|t⟩)` with the Pauli channels
`E_{s,t} = ⟨s| E(· ⊗ |t⟩⟨t|) |s⟩` on `ι`, and `T ∘ E_{s,t} = ⟨s| (T ∘ E)(· ⊗ |t⟩⟨t|) |s⟩` is
completely positive because `|s⟩` and `|t⟩` are real.

## Main definitions

* `BoundMagic.embed ι t`: the isometry `|a⟩ ↦ |a, t⟩`.
* `BoundMagic.blockRates p s t`: the error rates of `E_{s,t}`.
* `BoundMagic.partialTrace`: the partial trace over `κ`.

## Main statements

* `BoundMagic.isInCone_measure`: Theorem 1 (v), reduced form.
* `BoundMagic.isInCone_project`: Theorem 1 (v), post-measurement state.
* `BoundMagic.partialTrace_mem_boundSet`: Theorem 1 (iv).
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Cones over convex sets -/

section Cone

variable {α : Type*} {S : Set (Matrix α α ℂ)}

theorem IsInCone.zero (hS : S.Nonempty) : IsInCone S 0 := by
  obtain ⟨ρ, hρ⟩ := hS
  exact ⟨0, le_rfl, ρ, hρ, by simp⟩

theorem IsInCone.smul {X : Matrix α α ℂ} (hX : IsInCone S X) {c : ℝ} (hc : 0 ≤ c) :
    IsInCone S ((c : ℂ) • X) := by
  obtain ⟨d, hd, ρ, hρ, rfl⟩ := hX
  exact ⟨c * d, mul_nonneg hc hd, ρ, hρ, by rw [smul_smul]; push_cast; rfl⟩

theorem IsInCone.add (hS : Convex ℝ S) {X Y : Matrix α α ℂ} (hX : IsInCone S X)
    (hY : IsInCone S Y) : IsInCone S (X + Y) := by
  obtain ⟨c, hc, ρ, hρ, rfl⟩ := hX
  obtain ⟨d, hd, σ, hσ, rfl⟩ := hY
  rcases (add_nonneg hc hd).eq_or_lt with h | h
  · have hc0 : c = 0 := by linarith
    have hd0 : d = 0 := by linarith
    exact ⟨0, le_rfl, ρ, hρ, by simp [hc0, hd0]⟩
  · refine ⟨c + d, h.le, (c / (c + d)) • ρ + (d / (c + d)) • σ,
      hS hρ hσ (div_nonneg hc h.le) (div_nonneg hd h.le) (by field_simp), ?_⟩
    simp only [smul_add, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ h.ne']

theorem IsInCone.sum (hS : Convex ℝ S) (hne : S.Nonempty) {β : Type*} (s : Finset β)
    {X : β → Matrix α α ℂ} (hX : ∀ b ∈ s, IsInCone S (X b)) : IsInCone S (∑ b ∈ s, X b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsInCone.zero hne
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hX b (Finset.mem_insert_self b s)).add hS
      (ih fun b' hb' => hX b' (Finset.mem_insert_of_mem hb'))

end Cone

/-- Every element of `B_n` has trace one. -/
theorem trace_of_mem_boundSet {ρ : QubitOp ι} (hρ : ρ ∈ boundSet ι) : ρ.trace = 1 := by
  have hc : Convex ℝ {X : QubitOp ι | X.trace = 1} := by
    intro X hX Y hY a b _ _ hab
    change X.trace = 1 at hX
    change Y.trace = 1 at hY
    change (a • X + b • Y).trace = 1
    rw [trace_add, trace_smul, trace_smul, hX, hY, Complex.real_smul, Complex.real_smul]
    rw [mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  refine convexHull_min ?_ hc hρ
  rintro _ ⟨p, ω, hp, hω, rfl⟩
  simp [trace_pauliChannel, hp.sum_eq_one, hω.2]

theorem boundSet_nonempty : (boundSet ι).Nonempty :=
  ⟨_, subset_boundSet zeroState_mem_pptOutputs⟩

/-! ### Embedding a basis state of the register `κ` -/

variable (ι) in
/-- The isometry `V_t : |a⟩ ↦ |a, t⟩` from the register `ι` to `ι ⊕ κ`. -/
def embed (t : κ → F2) : Matrix (ι ⊕ κ → F2) (ι → F2) ℂ :=
  Matrix.of fun c a => if c = Sum.elim a t then 1 else 0

omit [DecidableEq ι] [DecidableEq κ] in
theorem embed_apply (t : κ → F2) (c : ι ⊕ κ → F2) (a : ι → F2) :
    embed ι t c a = if c = Sum.elim a t then 1 else 0 := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem eq_elim_iff {c : ι ⊕ κ → F2} {a : ι → F2} {t : κ → F2} :
    c = Sum.elim a t ↔ c ∘ Sum.inl = a ∧ c ∘ Sum.inr = t := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact (Sum.elim_comp_inl_inr c).symm

omit [DecidableEq κ] in
/-- `V_t X V_tᴴ = X ⊗ |t⟩⟨t|`. -/
theorem embed_mul_mul_conjTranspose (t : κ → F2) (X : QubitOp ι) :
    embed ι t * X * (embed ι t)ᴴ = tensorOp X (Matrix.single t t 1) := by
  ext c c'
  simp only [Matrix.mul_apply, conjTranspose_apply, embed_apply, tensorOp_apply,
    Matrix.single_apply, eq_elim_iff]
  rw [Finset.sum_eq_single (c' ∘ Sum.inl)]
  · rw [Finset.sum_eq_single (c ∘ Sum.inl)]
    · by_cases h1 : c ∘ Sum.inr = t <;> by_cases h2 : c' ∘ Sum.inr = t <;> aesop
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- `V_sᴴ X V_s` is the block `X (a, s) (b, s)`. -/
theorem conjTranspose_embed_mul_mul_embed (s : κ → F2) (X : QubitOp (ι ⊕ κ)) (a b : ι → F2) :
    ((embed ι s)ᴴ * X *
      embed ι s) a b = X (Sum.elim a s) (Sum.elim b s) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, embed_apply]
  rw [Finset.sum_eq_single (Sum.elim b s)]
  · rw [Finset.sum_eq_single (Sum.elim a s)] <;> simp (config := { contextual := true })
  · intro c _ hc; simp [hc]
  · simp

/-- `⟨s|t⟩ = δ_{st}`. -/
theorem conjTranspose_embed_mul_embed (s t : κ → F2) :
    (embed ι s)ᴴ * embed ι t =
      if s = t then 1 else 0 := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, embed_apply]
  rw [Finset.sum_eq_single (Sum.elim a s)]
  · have : Sum.elim a s = Sum.elim b t ↔ a = b ∧ s = t := by
      rw [eq_elim_iff]; simp
    rw [show ((if s = t then 1 else 0 : QubitOp ι)) a b = if a = b ∧ s = t then 1 else 0 by
      split_ifs with h1 h2 h2
      · rw [h2.1, one_apply_eq]
      · rw [one_apply_ne (fun h => h2 ⟨h, h1⟩)]
      · exact absurd h2.2 h1
      · rfl]
    simp [this]
  · intro c _ hc; simp [hc]
  · simp

omit [DecidableEq ι] [DecidableEq κ] in
/-- The isometry `V_t` is real. -/
theorem transpose_embed (t : κ → F2) :
    (embed ι t)ᵀ = (embed ι t)ᴴ := by
  ext a c
  simp only [transpose_apply, conjTranspose_apply, embed_apply]
  split_ifs <;> simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem tensorOp_one : tensorOp (1 : QubitOp ι) (1 : QubitOp κ) = 1 := by
  ext c c'
  have hcc : c = c' ↔ c ∘ Sum.inl = c' ∘ Sum.inl ∧ c ∘ Sum.inr = c' ∘ Sum.inr :=
    ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by
      rw [← Sum.elim_comp_inl_inr c, ← Sum.elim_comp_inl_inr c', h.1, h.2]⟩
  rw [tensorOp_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : c ∘ Sum.inl = c' ∘ Sum.inl <;> by_cases h2 : c ∘ Sum.inr = c' ∘ Sum.inr <;>
    simp [h1, h2, hcc]

/-- The isometries `V_t` resolve the identity: `∑_t V_t V_tᴴ = 1`. -/
theorem sum_embed_mul_conjTranspose :
    ∑ t : κ → F2, embed ι t * (embed ι t)ᴴ = 1 := by
  have h : ∀ t : κ → F2, embed ι t * (embed ι t)ᴴ =
      tensorOp (1 : QubitOp ι) (Matrix.single t t 1) := fun t => by
    rw [← embed_mul_mul_conjTranspose, Matrix.mul_one]
  simp only [h, ← tensorOp_sum_right, sum_single_one, tensorOp_one]

/-! ### Pauli matrices on the embedded register -/

/-- The phase of `σ_w |t⟩ = c |t + x_w⟩`. -/
noncomputable def embedPhase (w : Symp κ F2) (t : κ → F2) : ℂ := pauli w (t + Symp.x w) t

theorem star_embedPhase_mul_self (w : Symp κ F2) (t : κ → F2) :
    star (embedPhase w t) * embedPhase w t = 1 := by
  have hI := Complex.star_I_pow_mul_self
  have hs : ∀ k : ℕ, star ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := fun k => by
    rw [star_pow, ← mul_pow]; simp
  simp only [embedPhase, pauli_apply, ite_true, star_mul']
  calc _ = (star (Complex.I ^ (((Pauli.numY w : ℕ) : ZMod 4)).val) *
        Complex.I ^ (((Pauli.numY w : ℕ) : ZMod 4)).val) *
      (star ((-1 : ℂ) ^ (Symp.z w ⬝ᵥ t).val) * (-1) ^ (Symp.z w ⬝ᵥ t).val) := by ring
    _ = 1 := by rw [hI, hs, one_mul]

/-- `(σ_v ⊗ σ_w) V_t = c (V_{t + x_w} σ_v)` with the phase `c = ⟨t + x_w|σ_w|t⟩`. -/
theorem pauli_joinSymp_mul_embed (v : Symp ι F2) (w : Symp κ F2) (t : κ → F2) :
    pauli (joinSymp v w) * embed ι t =
      embedPhase w t • (embed ι (t + Symp.x w) * pauli v) := by
  ext c a
  rw [pauli_joinSymp, Matrix.mul_apply, Finset.sum_eq_single (Sum.elim a t), Matrix.smul_apply,
    Matrix.mul_apply, Finset.sum_eq_single (c ∘ Sum.inl)]
  · simp only [tensorOp_apply, embed_apply, elim_comp_inl, elim_comp_inr, ite_true, mul_one,
      smul_eq_mul, embedPhase, eq_elim_iff, true_and]
    rw [pauli_apply w, pauli_apply w]
    by_cases h : c ∘ Sum.inr = t + Symp.x w
    · simp only [h, ite_true]; ring
    · simp [h]
  · intro b _ hb; simp [embed_apply, eq_elim_iff, Ne.symm hb]
  · simp
  · intro c' _ hc'; simp [embed_apply, hc']
  · simp

/-! ### The channels `E_{s,t}` -/

/-- The error rates of the channel `E_{s,t} = ⟨s| E(· ⊗ |t⟩⟨t|) |s⟩` on the register `ι`:
those of `E` summed over the labels `w` on `κ` with `x_w = s + t`. -/
noncomputable def blockRates (p : Symp (ι ⊕ κ) F2 → ℝ) (s t : κ → F2) (v : Symp ι F2) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Symp κ F2 => s + Symp.x w = t), p (joinSymp v w)

/-- `⟨s|E(X)|s⟩ = ∑_t E_{s,t}(⟨t|X|t⟩)` (the paper's equation for the `Z_n` measurement). -/
theorem embed_pauliChannel_embed (p : Symp (ι ⊕ κ) F2 → ℝ) (s : κ → F2)
    (X : QubitOp (ι ⊕ κ)) :
    (embed ι s)ᴴ * pauliChannel p X * embed ι s =
      ∑ t, pauliChannel (blockRates p s t) ((embed ι t)ᴴ * X * embed ι t) := by
  have key : ∀ v w, (embed ι s)ᴴ *
      (pauli (joinSymp v w) * X * pauli (joinSymp v w)) * embed ι s =
      pauli v * ((embed ι (s + Symp.x w))ᴴ * X * embed ι (s + Symp.x w)) * pauli v := by
    intro v w
    have h1 := pauli_joinSymp_mul_embed v w s
    have h2 : (embed ι s)ᴴ * pauli (joinSymp v w) =
        star (embedPhase w s) • (pauli v * (embed ι (s + Symp.x w))ᴴ) := by
      have := congrArg conjTranspose h1
      rwa [conjTranspose_mul, conjTranspose_pauli, conjTranspose_smul, conjTranspose_mul,
        conjTranspose_pauli] at this
    calc (embed ι s)ᴴ *
          (pauli (joinSymp v w) * X * pauli (joinSymp v w)) * embed ι s
        = ((embed ι s)ᴴ * pauli (joinSymp v w)) * X * (pauli (joinSymp v w) * embed ι s) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h1, h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            star_embedPhase_mul_self, one_smul]
          simp only [Matrix.mul_assoc]
  simp only [pauliChannel, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [sum_joinSymp]
  simp only [key, blockRates]
  push_cast
  simp only [Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine (Finset.sum_fiberwise Finset.univ (fun w : Symp κ F2 => s + Symp.x w) _).symm.trans ?_
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.1 hw).2]

/-- `E_{s,t}(Y) = ⟨s| E(Y ⊗ |t⟩⟨t|) |s⟩`. -/
theorem pauliChannel_blockRates (p : Symp (ι ⊕ κ) F2 → ℝ) (s t : κ → F2) (Y : QubitOp ι) :
    pauliChannel (blockRates p s t) Y =
      (embed ι s)ᴴ * pauliChannel p (embed ι t * Y * (embed ι t)ᴴ) * embed ι s := by
  rw [embed_pauliChannel_embed, Finset.sum_eq_single t]
  · congr 1
    simp only [← Matrix.mul_assoc, conjTranspose_embed_mul_embed, ↓reduceIte, Matrix.one_mul]
    simp only [Matrix.mul_assoc, conjTranspose_embed_mul_embed, ↓reduceIte, Matrix.mul_one]
  · intro t' _ ht'
    simp only [← Matrix.mul_assoc, conjTranspose_embed_mul_embed, ht', ↓reduceIte]
    simp [pauliChannel]
  · simp

/-- `T ∘ E_{s,t} = ⟨s| (T ∘ E)(· ⊗ |t⟩⟨t|) |s⟩` is completely positive. -/
theorem IsPPTPauli.isKraus_blockRates {p : Symp (ι ⊕ κ) F2 → ℝ} (hp : IsPPTPauli p)
    (s t : κ → F2) : IsKraus fun Y : QubitOp ι => (pauliChannel (blockRates p s t) Y)ᵀ := by
  have h := hp.ppt.conj_comp (embed ι s)ᴴ (embed ι t)
  refine (funext fun Y => ?_ : (fun Y : QubitOp ι => (pauliChannel (blockRates p s t) Y)ᵀ) =
    fun Y => (embed ι s)ᴴ * (pauliChannel p (embed ι t * Y * (embed ι t)ᴴ))ᵀ *
      ((embed ι s)ᴴ)ᴴ) ▸ h
  rw [pauliChannel_blockRates, transpose_mul, transpose_mul, transpose_embed,
    conjTranspose_conjTranspose, ← transpose_embed, transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem blockRates_nonneg {p : Symp (ι ⊕ κ) F2 → ℝ} (hp : ∀ u, 0 ≤ p u) (s t : κ → F2)
    (v : Symp ι F2) : 0 ≤ blockRates p s t v :=
  Finset.sum_nonneg fun _ _ => hp _

/-! ### Measurement outcomes lie in the cone over `B` -/

/-- A Pauli channel with nonnegative error rates whose composition with the transposition is
completely positive maps a positive semidefinite operator into the cone over `B`. -/
theorem isInCone_pauliChannel {q : Symp ι F2 → ℝ} (hq : ∀ v, 0 ≤ q v)
    (hT : IsKraus fun X : QubitOp ι => (pauliChannel q X)ᵀ) {Y : QubitOp ι} (hY : Y.PosSemidef) :
    IsInCone (boundSet ι) (pauliChannel q Y) := by
  set m := ∑ v, q v with hm
  rcases (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hq v).eq_or_lt with hm0 | hm0
  · have : ∀ v, q v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hq v).1 hm0.symm v (Finset.mem_univ v)
    have : pauliChannel q Y = 0 := by simp [pauliChannel, this]
    rw [this]; exact IsInCone.zero boundSet_nonempty
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ Y.trace = w := by
    have h := hY.trace_nonneg
    refine ⟨Y.trace.re, (Complex.nonneg_iff.1 h).1, ?_⟩
    exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 h).2.symm)
  rcases hw0.eq_or_lt with hw0 | hw0
  · have : Y = 0 := (hY.trace_eq_zero_iff).1 (by rw [hw, ← hw0, Complex.ofReal_zero])
    rw [this, show pauliChannel q 0 = 0 by simp [pauliChannel]]
    exact IsInCone.zero boundSet_nonempty
  refine ⟨m * w, (mul_pos hm0 hw0).le, pauliChannel (fun v => q v / m) (((w⁻¹ : ℝ) : ℂ) • Y),
    subset_boundSet ⟨fun v => q v / m, ((w⁻¹ : ℝ) : ℂ) • Y, ?_, ?_, rfl⟩, ?_⟩
  · have hscale : ∀ X : QubitOp ι, (pauliChannel (fun v => q v / m) X)ᵀ =
        ((m⁻¹ : ℝ) : ℂ) • (pauliChannel q X)ᵀ := fun X => by
      rw [← transpose_smul]; congr 1
      simp only [pauliChannel, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun v _ => ?_
      push_cast; ring_nf
    refine ⟨fun v => div_nonneg (hq v) hm0.le, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hm0.ne']
    · simp only [hscale]
      exact hT.smul (inv_nonneg.2 hm0.le)
  · refine ⟨hY.smul (by exact_mod_cast (inv_nonneg.2 hw0.le)), ?_⟩
    rw [trace_smul, hw, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hw0.ne',
      Complex.ofReal_one]
  · rw [pauliChannel_smul]
    simp only [pauliChannel, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
    push_cast
    field_simp

/-- **Theorem 1 (v)** of arXiv:2611.34872, reduced form: measuring the register `κ` of
`ρ ∈ B_{ι ⊕ κ}` in the computational basis with outcome `s` leaves the register `ι` in
`⟨s|ρ|s⟩`, a nonnegative multiple of an element of `B_ι`. -/
theorem isInCone_measure {ρ : QubitOp (ι ⊕ κ)} (hρ : ρ ∈ boundSet (ι ⊕ κ)) (s : κ → F2) :
    IsInCone (boundSet ι) ((embed ι s)ᴴ * ρ * embed ι s) := by
  have hconv : Convex ℝ
      {X : QubitOp (ι ⊕ κ) | IsInCone (boundSet ι) ((embed ι s)ᴴ * X * embed ι s)} := by
    intro X hX Y hY a b ha hb _
    change IsInCone _ _ at hX hY ⊢
    have e : (embed ι s)ᴴ * (a • X + b • Y) * embed ι s =
        (a : ℂ) • ((embed ι s)ᴴ * X * embed ι s) + (b : ℂ) • ((embed ι s)ᴴ * Y * embed ι s) := by
      simp only [Matrix.mul_add, Matrix.add_mul, ← Complex.coe_smul, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [e]
    exact (hX.smul ha).add convex_boundSet (hY.smul hb)
  refine convexHull_min ?_ hconv hρ
  rintro _ ⟨p, ω, hp, hω, rfl⟩
  change IsInCone _ _
  rw [embed_pauliChannel_embed]
  exact IsInCone.sum convex_boundSet boundSet_nonempty _ fun t _ =>
    isInCone_pauliChannel (blockRates_nonneg hp.nonneg s t) (hp.isKraus_blockRates s t)
      (hω.1.conjTranspose_mul_mul_same _)

theorem single_mem_boundSet (s : κ → F2) : Matrix.single s s (1 : ℂ) ∈ boundSet κ := by
  have hd : pauliChannel (dephasing κ) (Matrix.single s s 1) = Matrix.single s s 1 := by
    rw [pauliChannel_dephasing]
    ext t u
    by_cases h : t = u
    · subst h; rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ h]; simp only [Matrix.single_apply]
      split_ifs with h1
      · exact absurd (h1.1.symm.trans h1.2) h
      · rfl
  have hst : IsState (Matrix.single s s (1 : ℂ)) := by
    refine ⟨?_, by simp⟩
    rw [single_eq_single_vecMulVec_single]
    convert posSemidef_vecMulVec_self_star (Pi.single s (1 : ℂ)) using 2
    ext u; simp [Pi.single_apply]
  exact subset_boundSet ⟨dephasing κ, _, isPPTPauli_dephasing, hst, hd.symm⟩

/-- **Theorem 1 (v)** of arXiv:2611.34872: measuring the register `κ` of `ρ ∈ B_{ι ⊕ κ}` in the
computational basis with outcome `s` gives the post-measurement operator
`Π_s ρ Π_s = ⟨s|ρ|s⟩ ⊗ |s⟩⟨s|`, a nonnegative multiple of an element of `B_{ι ⊕ κ}`. -/
theorem isInCone_project {ρ : QubitOp (ι ⊕ κ)} (hρ : ρ ∈ boundSet (ι ⊕ κ)) (s : κ → F2) :
    IsInCone (boundSet (ι ⊕ κ))
      ((embed ι s * (embed ι s)ᴴ) * ρ * (embed ι s * (embed ι s)ᴴ)) := by
  obtain ⟨c, hc, σ, hσ, he⟩ := isInCone_measure hρ s
  refine ⟨c, hc, tensorOp σ (Matrix.single s s 1),
    tensorOp_mem_boundSet hσ (single_mem_boundSet s), ?_⟩
  have : (embed ι s * (embed ι s)ᴴ) * ρ * (embed ι s * (embed ι s)ᴴ) =
      embed ι s * ((embed ι s)ᴴ * ρ * embed ι s) * (embed ι s)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, embed_mul_mul_conjTranspose, he, tensorOp_smul_left]

/-! ### Discarding the register `κ` -/

/-- The partial trace over the register `κ`: `(Tr_κ ρ)(a, b) = ∑_s ρ((a, s), (b, s))`. -/
def partialTrace (ρ : QubitOp (ι ⊕ κ)) : QubitOp ι :=
  Matrix.of fun a b => ∑ s : κ → F2, ρ (Sum.elim a s) (Sum.elim b s)

theorem partialTrace_eq_sum (ρ : QubitOp (ι ⊕ κ)) :
    partialTrace ρ = ∑ s : κ → F2, (embed ι s)ᴴ * ρ * embed ι s := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [conjTranspose_embed_mul_mul_embed]
  rfl

/-- **Theorem 1 (iv)** of arXiv:2611.34872: discarding qubits keeps a state in `B`:
`ρ ∈ B_{ι ⊕ κ}` implies `Tr_κ ρ ∈ B_ι`. -/
theorem partialTrace_mem_boundSet {ρ : QubitOp (ι ⊕ κ)} (hρ : ρ ∈ boundSet (ι ⊕ κ)) :
    partialTrace ρ ∈ boundSet ι := by
  obtain ⟨c, _, σ, hσ, he⟩ := IsInCone.sum convex_boundSet boundSet_nonempty Finset.univ
    fun s (_ : s ∈ Finset.univ) => isInCone_measure hρ s
  rw [← partialTrace_eq_sum] at he
  have htr : (partialTrace ρ).trace = 1 := by
    rw [partialTrace_eq_sum, trace_sum]
    simp only [Matrix.trace_mul_comm _ (embed ι _), ← Matrix.mul_assoc]
    rw [← trace_sum, ← Finset.sum_mul, sum_embed_mul_conjTranspose, Matrix.one_mul,
      trace_of_mem_boundSet hρ]
  rw [he, trace_smul, trace_of_mem_boundSet hσ, smul_eq_mul, mul_one,
    Complex.ofReal_eq_one] at htr
  rw [he, htr, Complex.ofReal_one, one_smul]
  exact hσ

theorem fidelity_conj_isometry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {A : Matrix β α ℂ} (hA : Aᴴ * A = 1) (X : Matrix α α ℂ) (v : α → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A * X * Aᴴ) *ᵥ (A *ᵥ v) = star v ⬝ᵥ X *ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp only [← Matrix.mul_assoc]
  rw [hA, Matrix.one_mul, Matrix.mul_assoc X, hA, Matrix.mul_one]

end BoundMagic
