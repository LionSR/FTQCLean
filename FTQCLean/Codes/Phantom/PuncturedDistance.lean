/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Phantom.QRM

/-!
# Distances of the punctured hypercube codes

arXiv:2601.20927 (phantom codes), App. `app:qrm/construction`, Thm. *Punctured hypercube codes are
phantom*: the punctured hypercube codes have parameters `[[2^D - 1, D, (d_X = 2^{D-1} - 1,
d_Z = 2)]]`. Here `D = m + 2`.

* `d_X`: an `X` logical is a punctured affine function `f ∈ RM(1, D)` with `f ≠ 0, 1`, of weight
  `2^{D-1}` on `F₂^D`; puncturing removes at most one point. The bound is attained by the
  punctured `1 + x_1`, which is `1` at the punctured point.
* `d_Z`: every `Z` logical is orthogonal to the all-ones `X` stabilizer, so has even weight; the
  weight-two `Z` logical of `CSSCode.puncturedHypercubeBasis` attains `2`.

## Main results

* `CSSCode.hammingNorm_comp_val_add`: puncturing at `0` lowers the weight by one exactly when the
  word is nonzero at `0`.
* `CSSCode.xDistance_puncturedHypercubeCode`: `d_X = 2^{D-1} - 1`.
* `CSSCode.zDistance_puncturedHypercubeCode`: `d_Z = 2`.
* `CSSCode.distance_puncturedHypercubeCode`: `d = min (2^{D-1} - 1) 2`, which is `2` for `D ≥ 3`
  (`distance_puncturedHypercubeCode_succ`).
-/

open Matrix Module Finset

namespace CSSCode

variable {m : ℕ}

/-- **Puncturing at `0`**: the weight of `g` restricted to the nonzero points, plus one if
`g 0 ≠ 0`, is the weight of `g` (used for the distances in arXiv:2601.20927, Thm. *Punctured
hypercube codes are phantom*). -/
theorem hammingNorm_comp_val_add {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2) :
    hammingNorm (g ∘ Subtype.val : {x : Fin n → ZMod 2 // x ≠ 0} → ZMod 2) +
      (if g 0 = 0 then 0 else 1) = hammingNorm g := by
  classical
  simp only [hammingNorm]
  rw [← Finset.card_filter_add_card_filter_not (p := fun x => x ≠ 0)
    (s := univ.filter fun x => g x ≠ 0)]
  congr 1
  · refine Finset.card_bij (fun y _ => y.val) (fun y hy => ?_) (fun y _ z _ h => Subtype.ext h)
      (fun x hx => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨hy, y.property⟩
    · simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨⟨x, hx.2⟩, by simpa using hx.1, rfl⟩
  · have : (univ.filter fun x => g x ≠ 0).filter (fun x => ¬ x ≠ 0) =
        if g 0 = 0 then ∅ else {0} := by
      ext x
      by_cases hx : x = 0 <;> by_cases hg : g 0 = 0 <;> simp [hx, hg]
    rw [this]
    split_ifs <;> simp

/-- Two distinct points carry a word of weight two. -/
theorem hammingNorm_single_add_single {κ : Type*} [Fintype κ] [DecidableEq κ] {p q : κ}
    (hpq : p ≠ q) : hammingNorm (Pi.single p 1 + Pi.single q 1 : κ → ZMod 2) = 2 := by
  have : (univ.filter fun i => (Pi.single p 1 + Pi.single q 1 : κ → ZMod 2) i ≠ 0) =
      {p, q} := by
    ext i
    by_cases hp : i = p
    · subst hp; simp [hpq]
    · by_cases hq : i = q
      · subst hq; simp [hp]
      · simp [hp, hq]
  rw [hammingNorm, this, card_pair hpq]

variable (m)

/-- **`X`-distance of the punctured hypercube code** (arXiv:2601.20927, Thm. *Punctured hypercube
codes are phantom*): `d_X = 2^{D-1} - 1`, `D = m + 2`. -/
theorem xDistance_puncturedHypercubeCode :
    (puncturedHypercubeCode m).xDistance = ((2 ^ (m + 1) - 1 : ℕ) : ℕ∞) := by
  have hw : ∀ f : (Fin (m + 2) → ZMod 2) → ZMod 2, f ∈ reedMuller 1 (m + 2) → f ≠ 0 → f ≠ 1 →
      hammingNorm f = 2 ^ (m + 1) := fun f hf h0 h1 => by
    have := two_mul_hammingNorm_of_mem_reedMuller_one hf h0 h1
    rw [pow_succ'] at this
    omega
  refine le_antisymm ?_ ?_
  · -- the witness `1 + x_0`, punctured
    set f := negMonomial ({0} : Finset (Fin (m + 2))) with hf
    have hfRM : f ∈ reedMuller 1 (m + 2) := by
      simpa using negMonomial_mem_reedMuller ({0} : Finset (Fin (m + 2)))
    have hf0 : f 0 = 1 := by simp [hf, negMonomial_apply]
    have hfw : hammingNorm f = 2 ^ (m + 1) := by
      rw [hf, hammingNorm_negMonomial]
      have h := hammingNorm_reedMullerMonomial ({0} : Finset (Fin (m + 2)))
      rw [card_singleton, pow_succ _ (m + 1)] at h
      omega
    set x : PuncturedPoint m → ZMod 2 := f ∘ Subtype.val with hx
    have hxmem : x ∈ (puncturedHypercubeCode m).C_Z.dual := by
      rw [dual_C_Z_puncturedHypercubeCode]
      exact LinearCode.mem_restrict.2 ⟨f, hfRM, rfl⟩
    have hxnot : x ∉ (puncturedHypercubeCode m).C_X := by
      intro h
      obtain ⟨g, hg, hgx⟩ := LinearCode.mem_restrict.1 h
      have hp1 : (Pi.single 0 1 : Fin (m + 2) → ZMod 2) ≠ 0 := by simp
      have hp2 : (Pi.single 1 1 : Fin (m + 2) → ZMod 2) ≠ 0 := by simp
      have e1 := congrFun hgx ⟨_, hp1⟩
      have e2 := congrFun hgx ⟨_, hp2⟩
      simp only [Function.comp_apply, hx, hf, negMonomial_apply] at e1 e2
      by_cases hg0 : g = 0
      · subst hg0
        simp [Pi.single_apply] at e2
      · rw [eq_one_of_mem_reedMuller_zero hg hg0] at e1
        simp at e1
    have hxw : hammingNorm x = 2 ^ (m + 1) - 1 := by
      have := hammingNorm_comp_val_add f
      rw [hf0, ite_eq_right one_ne_zero, hfw] at this
      change hammingNorm x + 1 = _ at this
      omega
    have := iInf_le (fun u : {u : PuncturedPoint m → F2 //
      u ∈ (puncturedHypercubeCode m).C_Z.dual ∧ u ∉ (puncturedHypercubeCode m).C_X} =>
        (hammingNorm u.val : ℕ∞)) ⟨x, hxmem, hxnot⟩
    rw [hxw] at this
    exact this
  · rw [le_xDistance_iff]
    intro x hxmem hlt
    rw [dual_C_Z_puncturedHypercubeCode] at hxmem
    obtain ⟨f, hfRM, rfl⟩ := LinearCode.mem_restrict.1 hxmem
    by_cases h0 : f = 0
    · subst h0
      exact Submodule.zero_mem _
    by_cases h1 : f = 1
    · subst h1
      exact one_mem_puncturedReedMuller 0 (m + 2)
    have := hammingNorm_comp_val_add f
    rw [hw f hfRM h0 h1] at this
    have hle : (if f 0 = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
    omega

/-- **`Z`-distance of the punctured hypercube code** (arXiv:2601.20927, Thm. *Punctured hypercube
codes are phantom*): `d_Z = 2`. -/
theorem zDistance_puncturedHypercubeCode : (puncturedHypercubeCode m).zDistance = 2 := by
  refine le_antisymm ?_ ?_
  · have B := isLogicalBasis_puncturedHypercube m
    have hnot : puncturedHypercubeZ m 0 ∉ (puncturedHypercubeCode m).C_Z := by
      intro h
      have h1 := LinearCode.mem_dual.1 (B.lx_mem 0) _ h
      rw [B.lz_dotProduct_lx, ite_eq_left rfl] at h1
      exact one_ne_zero h1
    have hw : hammingNorm (puncturedHypercubeZ m 0) = 2 := by
      refine hammingNorm_single_add_single fun h => ?_
      have := congrArg (fun p : PuncturedPoint m => p.val 0) h
      simp [zPoint₁, zPoint₂, otherIndex_ne] at this
    have := iInf_le (fun u : {u : PuncturedPoint m → F2 //
      u ∈ (puncturedHypercubeCode m).C_X.dual ∧ u ∉ (puncturedHypercubeCode m).C_Z} =>
        (hammingNorm u.val : ℕ∞)) ⟨puncturedHypercubeZ m 0, B.lz_mem 0, hnot⟩
    rw [hw] at this
    exact this
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, le_zDistance_iff]
    intro z hz hlt
    by_contra hnot
    have hz0 : z ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    have hone := LinearCode.mem_dual.1 hz 1 (one_mem_puncturedReedMuller 0 (m + 2))
    have hsum : ((hammingNorm z : ℕ) : ZMod 2) = 0 := by
      rw [← sum_zmod_two_eq_hammingNorm, ← hone, one_dotProduct]
    have hpos : hammingNorm z ≠ 0 := by rwa [Ne, hammingNorm_eq_zero]
    have h1 : hammingNorm z = 1 := by omega
    rw [h1] at hsum
    exact absurd hsum (by decide)

/-- **Distance of the punctured hypercube code** (arXiv:2601.20927, Thm. *Punctured hypercube
codes are phantom*): `d = min(d_X, d_Z) = min(2^{D-1} - 1, 2)`. -/
theorem distance_puncturedHypercubeCode :
    (puncturedHypercubeCode m).toStabCode.distance = min ((2 ^ (m + 1) - 1 : ℕ) : ℕ∞) 2 := by
  rw [distance_toStabCode, xDistance_puncturedHypercubeCode, zDistance_puncturedHypercubeCode]

/-- For `D ≥ 3` the punctured hypercube code has distance `2`. -/
theorem distance_puncturedHypercubeCode_succ :
    (puncturedHypercubeCode (m + 1)).toStabCode.distance = 2 := by
  rw [distance_puncturedHypercubeCode]
  have : 4 ≤ 2 ^ (m + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h : 2 ≤ 2 ^ (m + 1 + 1) - 1 := by
    rw [show m + 1 + 1 = m + 2 by omega]
    omega
  exact min_eq_right (by exact_mod_cast h)

end CSSCode
