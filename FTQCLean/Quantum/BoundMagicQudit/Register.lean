/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Tensor
import Mathlib.Analysis.Matrix.PosDef

/-!
# Discarding and measuring qudits keeps a state in `B`

The qudit version of `FTQCLean.Quantum.BoundMagic.Register` (arXiv:2611.34872, Theorem 1 (iv)
and (v), for qubits; arXiv:2611.41046, Lemma 2, for qudits), for a register `κ` of any number
of qudits split off the register `ι`.

* Measuring the register `κ` in the computational basis with outcome `s` maps `ρ ∈ B` to a
  nonnegative multiple of an element of `B`: both the reduced state `⟨s|ρ|s⟩` on `ι` and the
  post-measurement state `⟨s|ρ|s⟩ ⊗ |s⟩⟨s|` on `ι ⊕ κ`.
* Discarding the register `κ`: `Tr_κ ρ ∈ B_ι`.

A Weyl operator `W_v ⊗ W_w` satisfies `⟨s| (W_v ⊗ W_w) = c W_v ⟨s - a_w|` with a phase `c`,
so `⟨s|E(ω)|s⟩ = ∑_t E_{s,t}(⟨t|ω|t⟩)` with the Weyl channels
`E_{s,t} = ⟨s| E(· ⊗ |t⟩⟨t|) |s⟩` on `ι`, and `T ∘ E_{s,t} = ⟨s| (T ∘ E)(· ⊗ |t⟩⟨t|) |s⟩` is
completely positive because `|s⟩` and `|t⟩` are real. The cone lemmas (`BoundMagic.IsInCone`)
are those of the qubit file.

## Main statements

* `BoundMagicQudit.isInCone_measure`: measurement, reduced form.
* `BoundMagicQudit.isInCone_project`: measurement, post-measurement state.
* `BoundMagicQudit.partialTrace_mem_boundSet`: discarding qudits.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagicQudit

open BoundMagic

variable {d : ℕ} [NeZero d] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


/-- Every element of `B_n` has trace one. -/
theorem trace_of_mem_boundSet {ρ : Op d ι} (hρ : ρ ∈ boundSet d ι) : ρ.trace = 1 := by
  have hc : Convex ℝ {X : Op d ι | X.trace = 1} := by
    intro X hX Y hY a b _ _ hab
    change X.trace = 1 at hX
    change Y.trace = 1 at hY
    change (a • X + b • Y).trace = 1
    rw [trace_add, trace_smul, trace_smul, hX, hY, Complex.real_smul, Complex.real_smul]
    rw [mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  refine convexHull_min ?_ hc hρ
  rintro _ ⟨p, ω, hp, hω, rfl⟩
  simp [trace_weylChannel, hp.sum_eq_one, hω.2]

theorem boundSet_nonempty : (boundSet d ι).Nonempty :=
  ⟨_, subset_boundSet zeroState_mem_pptOutputs (d := d) (ι := ι)⟩

/-! ### Embedding a basis state of the register `κ` -/

variable (ι) in
/-- The isometry `V_t : |a⟩ ↦ |a, t⟩` from the register `ι` to `ι ⊕ κ`. -/
def embed (t : κ → ZMod d) : Matrix (ι ⊕ κ → ZMod d) (ι → ZMod d) ℂ :=
  Matrix.of fun c a => if c = Sum.elim a t then 1 else 0

omit [NeZero d] [DecidableEq ι] [DecidableEq κ] in
theorem embed_apply (t : κ → ZMod d) (c : ι ⊕ κ → ZMod d) (a : ι → ZMod d) :
    embed ι t c a = if c = Sum.elim a t then 1 else 0 := rfl

omit [NeZero d] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem eq_elim_iff {c : ι ⊕ κ → ZMod d} {a : ι → ZMod d} {t : κ → ZMod d} :
    c = Sum.elim a t ↔ c ∘ Sum.inl = a ∧ c ∘ Sum.inr = t := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact (Sum.elim_comp_inl_inr c).symm

omit [DecidableEq κ] in
/-- `V_t X V_tᴴ = X ⊗ |t⟩⟨t|`. -/
theorem embed_mul_mul_conjTranspose (t : κ → ZMod d) (X : Op d ι) :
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
theorem conjTranspose_embed_mul_mul_embed (s : κ → ZMod d) (X : Op d (ι ⊕ κ)) (a b : ι → ZMod d) :
    ((embed ι s)ᴴ * X *
      embed ι s) a b = X (Sum.elim a s) (Sum.elim b s) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, embed_apply]
  rw [Finset.sum_eq_single (Sum.elim b s)]
  · rw [Finset.sum_eq_single (Sum.elim a s)] <;> simp (config := { contextual := true })
  · intro c _ hc; simp [hc]
  · simp

/-- `⟨s|t⟩ = δ_{st}`. -/
theorem conjTranspose_embed_mul_embed (s t : κ → ZMod d) :
    (embed ι s)ᴴ * embed ι t =
      if s = t then 1 else 0 := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, embed_apply]
  rw [Finset.sum_eq_single (Sum.elim a s)]
  · have : Sum.elim a s = Sum.elim b t ↔ a = b ∧ s = t := by
      rw [eq_elim_iff]; simp
    rw [show ((if s = t then 1 else 0 : Op d ι)) a b = if a = b ∧ s = t then 1 else 0 by
      split_ifs with h1 h2 h2
      · rw [h2.1, one_apply_eq]
      · rw [one_apply_ne (fun h => h2 ⟨h, h1⟩)]
      · exact absurd h2.2 h1
      · rfl]
    simp [this]
  · intro c _ hc; simp [hc]
  · simp

omit [NeZero d] [DecidableEq ι] [DecidableEq κ] in
/-- The isometry `V_t` is real. -/
theorem transpose_embed (t : κ → ZMod d) :
    (embed ι t)ᵀ = (embed ι t)ᴴ := by
  ext a c
  simp only [transpose_apply, conjTranspose_apply, embed_apply]
  split_ifs <;> simp

omit [NeZero d] [DecidableEq ι] [DecidableEq κ] in
theorem tensorOp_one : tensorOp (1 : Op d ι) (1 : Op d κ) = 1 := by
  ext c c'
  have hcc : c = c' ↔ c ∘ Sum.inl = c' ∘ Sum.inl ∧ c ∘ Sum.inr = c' ∘ Sum.inr :=
    ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by
      rw [← Sum.elim_comp_inl_inr c, ← Sum.elim_comp_inl_inr c', h.1, h.2]⟩
  rw [tensorOp_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : c ∘ Sum.inl = c' ∘ Sum.inl <;> by_cases h2 : c ∘ Sum.inr = c' ∘ Sum.inr <;>
    simp [h1, h2, hcc]

/-- The isometries `V_t` resolve the identity: `∑_t V_t V_tᴴ = 1`. -/
theorem sum_embed_mul_conjTranspose :
    ∑ t : κ → ZMod d, embed ι t * (embed ι t)ᴴ = 1 := by
  have h : ∀ t : κ → ZMod d, embed ι t * (embed ι t)ᴴ =
      tensorOp (1 : Op d ι) (Matrix.single t t 1) := fun t => by
    rw [← embed_mul_mul_conjTranspose, Matrix.mul_one]
  simp only [h, ← tensorOp_sum_right, sum_single_one, tensorOp_one]

/-! ### Weyl operators on the embedded register -/

/-- `⟨s| (W_v ⊗ W_w) = χ(b_w · (s - a_w)) W_v ⟨s - a_w|`. -/
theorem conjTranspose_embed_mul_weyl (v : Lab d ι) (w : Lab d κ) (s : κ → ZMod d) :
    (embed ι s)ᴴ * weyl (joinLab v w) =
      chi (w.2 ⬝ᵥ (s - w.1)) • (weyl v * (embed ι (s - w.1))ᴴ) := by
  ext a c
  obtain ⟨c1, c2, rfl⟩ : ∃ (c1 : ι → ZMod d) (c2 : κ → ZMod d), c = Sum.elim c1 c2 :=
    ⟨c ∘ Sum.inl, c ∘ Sum.inr, (Sum.elim_comp_inl_inr c).symm⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.elim a s), Matrix.smul_apply,
    Matrix.mul_apply, Finset.sum_eq_single c1]
  · have he : Sum.elim c1 c2 + Sum.elim v.1 w.1 = Sum.elim (c1 + v.1) (c2 + w.1) := by
      funext i; cases i <;> rfl
    have hs : Sum.elim c1 c2 = Sum.elim c1 (s - w.1) ↔ c2 = s - w.1 := by
      rw [eq_elim_iff]; simp
    simp only [conjTranspose_apply, embed_apply, weyl_apply, joinLab, ite_true, star_one,
      one_mul, he, eq_elim_iff, elim_comp_inl, elim_comp_inr, sumElim_dotProduct_sumElim,
      smul_eq_mul, hs]
    by_cases h1 : a = c1 + v.1 <;> by_cases h2 : s = c2 + w.1
    · subst h1 h2
      simp only [true_and, add_sub_cancel_right, ite_true, chi_add, star_one]
      ring
    · have h2' : ¬ c2 = s - w.1 := fun h => h2 (by rw [h]; abel)
      simp [h2, h2']
    · simp [h1]
    · simp [h1]
  · intro b _ hb
    simp [embed_apply, eq_elim_iff, Ne.symm hb]
  · simp
  · intro c' _ hc'
    simp [embed_apply, hc']
  · simp

/-! ### The channels `E_{s,t}` -/

/-- The error rates of the channel `E_{s,t} = ⟨s| E(· ⊗ |t⟩⟨t|) |s⟩` on the register `ι`:
those of `E` summed over the labels `w` on `κ` with `s - a_w = t`. -/
noncomputable def blockRates (p : Lab d (ι ⊕ κ) → ℝ) (s t : κ → ZMod d) (v : Lab d ι) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Lab d κ => s - w.1 = t), p (joinLab v w)

/-- `⟨s|E(X)|s⟩ = ∑_t E_{s,t}(⟨t|X|t⟩)` . -/
theorem embed_weylChannel_embed (p : Lab d (ι ⊕ κ) → ℝ) (s : κ → ZMod d)
    (X : Op d (ι ⊕ κ)) :
    (embed ι s)ᴴ * weylChannel p X * embed ι s =
      ∑ t, weylChannel (blockRates p s t) ((embed ι t)ᴴ * X * embed ι t) := by
  have key : ∀ v w, (embed ι s)ᴴ *
      (weyl (joinLab v w) * X * (weyl (joinLab v w))ᴴ) * embed ι s =
      weyl v * ((embed ι (s - w.1))ᴴ * X * embed ι (s - w.1)) * (weyl v)ᴴ := by
    intro v w
    have h1 := conjTranspose_embed_mul_weyl v w s
    have h2 : (weyl (joinLab v w))ᴴ * embed ι s =
        star (chi (w.2 ⬝ᵥ (s - w.1))) • (embed ι (s - w.1) * (weyl v)ᴴ) := by
      have := congrArg conjTranspose h1
      rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_mul,
        conjTranspose_conjTranspose] at this
    calc (embed ι s)ᴴ *
          (weyl (joinLab v w) * X * (weyl (joinLab v w))ᴴ) * embed ι s
        = ((embed ι s)ᴴ * weyl (joinLab v w)) * X * ((weyl (joinLab v w))ᴴ * embed ι s) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h1, h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm,
            star_chi_mul_chi, one_smul]
          simp only [Matrix.mul_assoc]
  simp only [weylChannel, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [sum_joinLab]
  simp only [key, blockRates]
  push_cast
  simp only [Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine (Finset.sum_fiberwise Finset.univ (fun w : Lab d κ => s - w.1) _).symm.trans ?_
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.1 hw).2]

/-- `E_{s,t}(Y) = ⟨s| E(Y ⊗ |t⟩⟨t|) |s⟩`. -/
theorem weylChannel_blockRates (p : Lab d (ι ⊕ κ) → ℝ) (s t : κ → ZMod d) (Y : Op d ι) :
    weylChannel (blockRates p s t) Y =
      (embed ι s)ᴴ * weylChannel p (embed ι t * Y * (embed ι t)ᴴ) * embed ι s := by
  rw [embed_weylChannel_embed, Finset.sum_eq_single t]
  · congr 1
    simp only [← Matrix.mul_assoc, conjTranspose_embed_mul_embed, ↓reduceIte, Matrix.one_mul]
    simp only [Matrix.mul_assoc, conjTranspose_embed_mul_embed, ↓reduceIte, Matrix.mul_one]
  · intro t' _ ht'
    simp only [← Matrix.mul_assoc, conjTranspose_embed_mul_embed, ht', ↓reduceIte]
    simp [weylChannel]
  · simp

/-- `T ∘ E_{s,t} = ⟨s| (T ∘ E)(· ⊗ |t⟩⟨t|) |s⟩` is completely positive. -/
theorem IsPPTWeyl.isKraus_blockRates {p : Lab d (ι ⊕ κ) → ℝ} (hp : IsPPTWeyl p)
    (s t : κ → ZMod d) : IsKraus fun Y : Op d ι => (weylChannel (blockRates p s t) Y)ᵀ := by
  have h := hp.ppt.conj_comp (embed ι s)ᴴ (embed ι t)
  refine (funext fun Y => ?_ : (fun Y : Op d ι => (weylChannel (blockRates p s t) Y)ᵀ) =
    fun Y => (embed ι s)ᴴ * (weylChannel p (embed ι t * Y * (embed ι t)ᴴ))ᵀ *
      ((embed ι s)ᴴ)ᴴ) ▸ h
  rw [weylChannel_blockRates, transpose_mul, transpose_mul, transpose_embed,
    conjTranspose_conjTranspose, ← transpose_embed, transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem blockRates_nonneg {p : Lab d (ι ⊕ κ) → ℝ} (hp : ∀ u, 0 ≤ p u) (s t : κ → ZMod d)
    (v : Lab d ι) : 0 ≤ blockRates p s t v :=
  Finset.sum_nonneg fun _ _ => hp _

/-! ### Measurement outcomes lie in the cone over `B` -/

/-- A Weyl channel with nonnegative error rates whose composition with the transposition is
completely positive maps a positive semidefinite operator into the cone over `B`. -/
theorem isInCone_weylChannel {q : Lab d ι → ℝ} (hq : ∀ v, 0 ≤ q v)
    (hT : IsKraus fun X : Op d ι => (weylChannel q X)ᵀ) {Y : Op d ι} (hY : Y.PosSemidef) :
    IsInCone (boundSet d ι) (weylChannel q Y) := by
  set m := ∑ v, q v with hm
  rcases (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hq v).eq_or_lt with hm0 | hm0
  · have : ∀ v, q v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hq v).1 hm0.symm v (Finset.mem_univ v)
    have : weylChannel q Y = 0 := by simp [weylChannel, this]
    rw [this]; exact IsInCone.zero boundSet_nonempty
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ Y.trace = w := by
    have h := hY.trace_nonneg
    refine ⟨Y.trace.re, (Complex.nonneg_iff.1 h).1, ?_⟩
    exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 h).2.symm)
  rcases hw0.eq_or_lt with hw0 | hw0
  · have : Y = 0 := (hY.trace_eq_zero_iff).1 (by rw [hw, ← hw0, Complex.ofReal_zero])
    rw [this, show weylChannel q 0 = 0 by simp [weylChannel]]
    exact IsInCone.zero boundSet_nonempty
  refine ⟨m * w, (mul_pos hm0 hw0).le, weylChannel (fun v => q v / m) (((w⁻¹ : ℝ) : ℂ) • Y),
    subset_boundSet ⟨fun v => q v / m, ((w⁻¹ : ℝ) : ℂ) • Y, ?_, ?_, rfl⟩, ?_⟩
  · have hscale : ∀ X : Op d ι, (weylChannel (fun v => q v / m) X)ᵀ =
        ((m⁻¹ : ℝ) : ℂ) • (weylChannel q X)ᵀ := fun X => by
      rw [← transpose_smul]; congr 1
      simp only [weylChannel, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun v _ => ?_
      push_cast; ring_nf
    refine ⟨fun v => div_nonneg (hq v) hm0.le, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hm0.ne']
    · simp only [hscale]
      exact hT.smul (inv_nonneg.2 hm0.le)
  · refine ⟨hY.smul (by exact_mod_cast (inv_nonneg.2 hw0.le)), ?_⟩
    rw [trace_smul, hw, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hw0.ne',
      Complex.ofReal_one]
  · rw [weylChannel_smul]
    simp only [weylChannel, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
    push_cast
    field_simp

/-- **Measurement**, reduced form (arXiv:2611.41046, Lemma 2; arXiv:2611.34872, Theorem 1 (v),
for qubits): measuring the register `κ` of `ρ ∈ B_{ι ⊕ κ}` in the computational basis with
outcome `s` leaves the register `ι` in
`⟨s|ρ|s⟩`, a nonnegative multiple of an element of `B_ι`. -/
theorem isInCone_measure {ρ : Op d (ι ⊕ κ)} (hρ : ρ ∈ boundSet d (ι ⊕ κ)) (s : κ → ZMod d) :
    IsInCone (boundSet d ι) ((embed ι s)ᴴ * ρ * embed ι s) := by
  have hconv : Convex ℝ
      {X : Op d (ι ⊕ κ) | IsInCone (boundSet d ι) ((embed ι s)ᴴ * X * embed ι s)} := by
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
  rw [embed_weylChannel_embed]
  exact IsInCone.sum convex_boundSet boundSet_nonempty _ fun t _ =>
    isInCone_weylChannel (blockRates_nonneg hp.nonneg s t) (hp.isKraus_blockRates s t)
      (hω.1.conjTranspose_mul_mul_same _)

theorem single_mem_boundSet (s : κ → ZMod d) : Matrix.single s s (1 : ℂ) ∈ boundSet d κ := by
  have hd : weylChannel (dephasing d κ) (Matrix.single s s 1) = Matrix.single s s 1 := by
    rw [weylChannel_dephasing]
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
  exact subset_boundSet ⟨dephasing d κ, _, isPPTWeyl_dephasing, hst, hd.symm⟩

/-- **Measurement** (arXiv:2611.41046, Lemma 2; arXiv:2611.34872, Theorem 1 (v), for qubits):
measuring the register `κ` of `ρ ∈ B_{ι ⊕ κ}` in the computational basis with outcome `s` gives
the post-measurement operator
`Π_s ρ Π_s = ⟨s|ρ|s⟩ ⊗ |s⟩⟨s|`, a nonnegative multiple of an element of `B_{ι ⊕ κ}`. -/
theorem isInCone_project {ρ : Op d (ι ⊕ κ)} (hρ : ρ ∈ boundSet d (ι ⊕ κ)) (s : κ → ZMod d) :
    IsInCone (boundSet d (ι ⊕ κ))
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
def partialTrace (ρ : Op d (ι ⊕ κ)) : Op d ι :=
  Matrix.of fun a b => ∑ s : κ → ZMod d, ρ (Sum.elim a s) (Sum.elim b s)

theorem partialTrace_eq_sum (ρ : Op d (ι ⊕ κ)) :
    partialTrace ρ = ∑ s : κ → ZMod d, (embed ι s)ᴴ * ρ * embed ι s := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [conjTranspose_embed_mul_mul_embed]
  rfl

/-- **Discarding qudits** keeps a state in `B` (arXiv:2611.41046, Lemma 2;
arXiv:2611.34872, Theorem 1 (iv), for qubits): `ρ ∈ B_{ι ⊕ κ}` implies `Tr_κ ρ ∈ B_ι`. -/
theorem partialTrace_mem_boundSet {ρ : Op d (ι ⊕ κ)} (hρ : ρ ∈ boundSet d (ι ⊕ κ)) :
    partialTrace ρ ∈ boundSet d ι := by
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

end BoundMagicQudit
