/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.StabLength
import FTQCLean.Codes.Quantum.TransversalT.SplitProjLength7

/-!
# The linear-programming length bounds for stabilizer codes, CSS or not

Let `S` be a stabilizer code (not necessarily CSS) whose code space `T^{⊗n}` preserves, with
`(T^{⊗n})^4` not a scalar there, `|0…0⟩` fixed by the Z-type stabilizers (`ZFixed S 0`), distance
at least `d`, and every nonzero Z-type stabilizer of weight at least `d` (`hZ`; this follows
from non-degeneracy, every stabilizer of weight at least `d`).

`isTransversalTCode_xParts`: the X-parts of the stabilizers (`xParts S`) and an odd-weight
`Z`-fixed string `x` satisfy `IsTransversalTCode` with X and Z distance `d`. Hence the CSS bounds
apply (`thirtyThree_le_card_of_stab`: `d = 5 ⇒ n ≥ 33`; `fifty_le_card_of_stab`: `d = 7 ⇒ n ≥ 50`;
`fortyNine_le_card_of_stab`: `d = 5 ⇒ n ≥ 49`; `seventySeven_le_card_of_stab`: `d = 7 ⇒ n ≥ 77`).
In the last two the hypothesis `hZ` already excludes Z stabilizers of weight 1 or 2.

## Proof of the X distance

The criterion of `StabDiagonal.lean` with `s = 0` and `s` any `Z`-fixed string gives
`|a ∧ s| ≡ 0 (mod 4)` for `a ∈ xParts S` and `s ⊥ zParts S` (`four_dvd_overlap`), so
`a * w ∈ zParts S` for `w ⊥ zParts S` (`mul_mem_zParts`). Every qubit carries a nonzero X-part,
else `Z_j` would be a logical operator or a stabilizer of weight 1 (`exists_x_ne_zero`). For
`w = x + a` pick such an X-part `P.x` meeting `w`; then `P.x * w` is a nonzero Z-type stabilizer,
of weight at least `d` and at most `wt w`. This is the argument of Rengaswamy, Calderbank, Newman
and Pfister (arXiv:1910.09333, proof of Corollary 10), with the covering step made explicit.

Not covered: Z-type stabilizers with sign `-1` on `|0…0⟩` (patterns of `T` and `T†`), where the
weights of the X-parts are only signed-divisible and the Plotkin and linear-programming steps fail.
-/

open Finset Matrix Pauli

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Z-parts of the Z-type stabilizers. -/
def zParts (S : StabCode ι) : LinearCode (ZMod 2) ι :=
  (S.hat ⊓ LinearMap.ker Symp.x).map Symp.z

omit [DecidableEq ι] in
theorem mem_zParts {S : StabCode ι} {u : ι → ZMod 2} :
    u ∈ zParts S ↔ ∃ Q ∈ S, Q.x = 0 ∧ Q.z = u := by
  simp only [zParts, Submodule.mem_map, Submodule.mem_inf, StabCode.mem_hat, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, ⟨⟨Q, hQ, rfl⟩, hx⟩, rfl⟩
    exact ⟨Q, hQ, hx, rfl⟩
  · rintro ⟨Q, hQ, hx, rfl⟩
    exact ⟨_, ⟨⟨Q, hQ, rfl⟩, hx⟩, rfl⟩

omit [DecidableEq ι] in
/-- Stabilizers commute with the Z-type stabilizers. -/
theorem dot_z_eq_zero {S : StabCode ι} {P Q : Pauli ι} (hP : P ∈ S) (hQ : Q ∈ S) (hQx : Q.x = 0) :
    P.x ⬝ᵥ Q.z = 0 := by
  have h := Symp.mem_dual.1 (S.hat_le_dual (StabCode.mem_hat.2 ⟨P, hP, rfl⟩)) _
    (StabCode.mem_hat.2 ⟨Q, hQ, rfl⟩)
  simp only [Symp.form, LinearMap.mk₂_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, hQx,
    zero_dotProduct, sub_zero] at h
  rwa [dotProduct_comm] at h

/-- With `|0…0⟩` fixed by the Z-type stabilizers, the Z-fixed strings are `(zParts S)^⊥`. -/
theorem zFixed_iff {S : StabCode ι} (h0 : ZFixed S 0) {s : ι → F2} :
    ZFixed S s ↔ s ∈ (zParts S).dual := by
  rw [LinearCode.mem_dual]
  constructor
  · intro hs u hu
    obtain ⟨Q, hQ, hx, rfl⟩ := mem_zParts.1 hu
    have e0 := h0 Q hQ hx
    have e1 := hs Q hQ hx
    rw [toMatrix_apply] at e0 e1
    simp only [hx, add_zero, ↓reduceIte, dotProduct_zero] at e0 e1
    rw [ZMod.val_zero, pow_zero, mul_one] at e0
    rw [e0, one_mul] at e1
    rcases LinearCode.zmod2_cases (Q.z ⬝ᵥ s) with h | h
    · exact h
    · rw [h, show ZMod.val (1 : ZMod 2) = 1 from rfl] at e1
      norm_num at e1
  · intro hs Q hQ hx
    have e0 := h0 Q hQ hx
    rw [toMatrix_apply] at e0 ⊢
    simp only [hx, add_zero, ↓reduceIte, dotProduct_zero] at e0 ⊢
    rw [ZMod.val_zero, pow_zero, mul_one] at e0
    rw [e0, one_mul, hs _ (mem_zParts.2 ⟨Q, hQ, hx, rfl⟩), ZMod.val_zero, pow_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem triple_count (a w y : ι → ZMod 2) [Fintype ι] :
    #{i | a i = 1 ∧ (w + y) i = 1} + 2 * #{i | a i = 1 ∧ w i = 1 ∧ y i = 1} =
      #{i | a i = 1 ∧ w i = 1} + #{i | a i = 1 ∧ y i = 1} := by
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases LinearCode.zmod2_cases (a i) with h | h <;>
    rcases LinearCode.zmod2_cases (w i) with h' | h' <;>
      rcases LinearCode.zmod2_cases (y i) with h'' | h'' <;> simp [h, h', h'']

section

variable {S : StabCode ι}
    (hT : ∀ ψ ∈ S.codeSpace, (Clifford.transversalT ι) *ᵥ ψ ∈ S.codeSpace)
    (h0 : ZFixed S 0)

include hT h0 in
/-- X-parts overlap every `Z`-fixed string in a multiple of 4. -/
theorem four_dvd_overlap {a s : ι → F2} (ha : a ∈ xParts S) (hs : s ∈ (zParts S).dual) :
    #{i | a i = 1 ∧ s i = 1} % 4 = 0 := by
  obtain ⟨P, hP, rfl⟩ := mem_xParts.1 ha
  have c1 := (transversalT_mem_codeSpace_iff S).1 hT P hP s ((zFixed_iff h0).2 hs)
  have c0 := (transversalT_mem_codeSpace_iff S).1 hT P hP 0 h0
  simp only [zero_add, hammingNorm_zero, Nat.zero_mod] at c0
  have e := hammingNorm_add_add_two_mul s P.x
  have hc : #{i | s i = 1 ∧ P.x i = 1} = #{i | P.x i = 1 ∧ s i = 1} := by
    congr 1
    ext i
    simp [and_comm]
  omega

include hT h0 in
/-- For `a ∈ xParts S` and `w ⊥ zParts S`, the product `a * w` is in `zParts S`. -/
theorem mul_mem_zParts {a w : ι → F2} (ha : a ∈ xParts S) (hw : w ∈ (zParts S).dual) :
    (fun i => a i * w i) ∈ zParts S := by
  rw [← LinearCode.dual_dual (zParts S), LinearCode.mem_dual]
  intro y hy
  have h1 := four_dvd_overlap hT h0 ha hw
  have h2 := four_dvd_overlap hT h0 ha hy
  have h3 := four_dvd_overlap hT h0 ha ((zParts S).dual.add_mem hw hy)
  have h := triple_count a w y
  rw [dotProduct_eq_card, ZMod.natCast_eq_zero_iff_even]
  have : #{i | y i = 1 ∧ a i * w i = 1} = #{i | a i = 1 ∧ w i = 1 ∧ y i = 1} := by
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rcases LinearCode.zmod2_cases (a i) with h | h <;>
      rcases LinearCode.zmod2_cases (w i) with h' | h' <;> simp [h, h']
  rw [this, Nat.even_iff]
  omega

end

/-- Z distance of the CSS shadow, for any `Z`-fixed logical string `x`. -/
theorem zDist_xParts {S : StabCode ι} (h0 : ZFixed S 0) {d : ℕ} (hd : S.DistGE d) {x : ι → F2}
    (hx : ZFixed S x) : ∀ u ∈ (xParts S).dual, x ⬝ᵥ u ≠ 0 → d ≤ hammingNorm u := by
  intro u hu hxu
  by_contra hlt
  push Not at hlt
  have hv : Symp.mk 0 u ∈ Symp.dual S.hat := by
    rw [Symp.mem_dual]
    intro v hv
    obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hv
    have := LinearCode.mem_dual.1 hu P.x (mem_xParts.2 ⟨P, hP, rfl⟩)
    simp [Symp.form, this]
  have hmem := (StabCode.distGE_iff_symp.1 hd) _ hv (by rwa [← hammingNorm_eq_weight_mk])
  obtain ⟨Q, hQ, hQs⟩ := StabCode.mem_hat.1 hmem
  have hQx : Q.x = 0 := by rw [← GenPauli.x_toSymp, hQs]; rfl
  have hQz : Q.z = u := by rw [← GenPauli.z_toSymp, hQs]; rfl
  have := LinearCode.mem_dual.1 ((zFixed_iff h0).1 hx) u (mem_zParts.2 ⟨Q, hQ, hQx, hQz⟩)
  rw [dotProduct_comm] at this
  exact hxu this

omit [DecidableEq ι] in
/-- Every qubit carries a nonzero X-part, if Z-type stabilizers have weight at least 2 and the
distance is at least 2. -/
theorem exists_x_ne_zero {S : StabCode ι} {d : ℕ} (hd2 : 2 ≤ d) (hd : S.DistGE d)
    (hZ : ∀ u ∈ zParts S, u ≠ 0 → d ≤ hammingNorm u) (j : ι) : ∃ P ∈ S, P.x j ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hv : Symp.mk 0 (Pi.single j (1 : F2) : ι → F2) ∈ Symp.dual S.hat := by
    rw [Symp.mem_dual]
    intro v hv
    obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hv
    simp [Symp.form, dotProduct_single, h P hP]
  have hw : hammingNorm (Pi.single j (1 : F2) : ι → F2) = 1 := by
    rw [hammingNorm]
    rw [show (univ.filter fun i => (Pi.single j (1 : F2) : ι → F2) i ≠ 0) = {j} by
      ext i; by_cases hij : i = j <;> simp [hij, Pi.single_apply]]
    rfl
  have hmem := (StabCode.distGE_iff_symp.1 hd) _ hv
    (by rw [← hammingNorm_eq_weight_mk, hw]; omega)
  obtain ⟨Q, hQ, hQs⟩ := StabCode.mem_hat.1 hmem
  have hQx : Q.x = 0 := by rw [← GenPauli.x_toSymp, hQs]; rfl
  have hQz : Q.z = (Pi.single j (1 : F2) : ι → F2) := by rw [← GenPauli.z_toSymp, hQs]; rfl
  have := hZ _ (mem_zParts.2 ⟨Q, hQ, hQx, hQz⟩) (by simp)
  omega

/-- **The CSS shadow has the X distance.** For a stabilizer code with transversal `T` acting as a
non-Clifford gate, `|0…0⟩` fixed by the Z-type stabilizers, distance at least `d ≥ 2`, and every
nonzero Z-type stabilizer of weight at least `d`, the X-parts of the stabilizers and an
odd-weight `Z`-fixed string satisfy `IsTransversalTCode`. -/
theorem isTransversalTCode_xParts {S : StabCode ι}
    (hT : ∀ ψ ∈ S.codeSpace, (Clifford.transversalT ι) *ᵥ ψ ∈ S.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ S.codeSpace, ((Clifford.transversalT ι) ^ 4) *ᵥ ψ = c • ψ)
    (h0 : ZFixed S 0) {d : ℕ} (hd2 : 2 ≤ d) (hd : S.DistGE d)
    (hZ : ∀ u ∈ zParts S, u ≠ 0 → d ≤ hammingNorm u) :
    ∃ x r, IsTransversalTCode (xParts S) x r d := by
  obtain ⟨x, hx, hodd⟩ := exists_zFixed_odd hNC
  have hcrit := (transversalT_mem_codeSpace_iff S).1 hT
  have hxd : x ∈ (zParts S).dual := (zFixed_iff h0).1 hx
  have hA : ∀ a ∈ xParts S, a ∈ (zParts S).dual := fun a ha => by
    obtain ⟨P, hP, rfl⟩ := mem_xParts.1 ha
    refine LinearCode.mem_dual.2 fun u hu => ?_
    obtain ⟨Q, hQ, hQx, rfl⟩ := mem_zParts.1 hu
    rw [dotProduct_comm]
    exact dot_z_eq_zero hP hQ hQx
  refine ⟨x, hammingNorm x % 8, ⟨fun a ha => ?_, fun a ha => ?_, by omega, fun a ha => ?_,
    zDist_xParts h0 hd hx⟩⟩
  · obtain ⟨P, hP, rfl⟩ := mem_xParts.1 ha
    simpa using hcrit P hP 0 h0
  · obtain ⟨P, hP, rfl⟩ := mem_xParts.1 ha
    exact hcrit P hP x hx
  · -- X distance
    set w := x + a
    have hw : w ∈ (zParts S).dual := (zParts S).dual.add_mem hxd (hA a ha)
    have hw0 : w ≠ 0 := by
      intro h0'
      obtain ⟨P, hP, rfl⟩ := mem_xParts.1 ha
      have := hcrit P hP 0 h0
      simp only [zero_add, hammingNorm_zero, Nat.zero_mod] at this
      have hxa : x = P.x := by
        funext i
        have := congrFun h0' i
        simp only [w, Pi.add_apply, Pi.zero_apply] at this
        rw [eq_neg_of_add_eq_zero_left this, ZMod.neg_eq_self_mod_two]
      rw [hxa] at hodd
      omega
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
    obtain ⟨P, hP, hPj⟩ := exists_x_ne_zero hd2 hd hZ j
    have hm := mul_mem_zParts hT h0 (mem_xParts.2 ⟨P, hP, rfl⟩) hw
    have hm0 : (fun i => P.x i * w i) ≠ 0 := by
      intro h'
      have := congrFun h' j
      simp only [Pi.zero_apply] at this
      rcases mul_eq_zero.1 this with h'' | h''
      · exact hPj h''
      · exact hj h''
    have := hZ _ hm hm0
    refine this.trans (card_le_card fun i hi => ?_)
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun h' => hi (by rw [h', mul_zero])

omit [DecidableEq ι] in
/-- Nonzero words of `(xParts S)^⊥` have weight at least `min(d, d_Z)`; in particular at least 3
when `d ≥ 3` and Z-type stabilizers have weight at least `d`. -/
theorem three_le_of_mem_dual {S : StabCode ι} {d : ℕ} (hd3 : 3 ≤ d) (hd : S.DistGE d)
    (hZ : ∀ u ∈ zParts S, u ≠ 0 → d ≤ hammingNorm u) :
    ∀ u ∈ (xParts S).dual, u ≠ 0 → 3 ≤ hammingNorm u := by
  intro u hu hu0
  by_contra hlt
  push Not at hlt
  have hv : Symp.mk 0 u ∈ Symp.dual S.hat := by
    rw [Symp.mem_dual]
    intro v hv
    obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hv
    have := LinearCode.mem_dual.1 hu P.x (mem_xParts.2 ⟨P, hP, rfl⟩)
    simp [Symp.form, this]
  have hmem := (StabCode.distGE_iff_symp.1 hd) _ hv
    (by rw [← hammingNorm_eq_weight_mk]; omega)
  obtain ⟨Q, hQ, hQs⟩ := StabCode.mem_hat.1 hmem
  have hQx : Q.x = 0 := by rw [← GenPauli.x_toSymp, hQs]; rfl
  have hQz : Q.z = u := by rw [← GenPauli.z_toSymp, hQs]; rfl
  have := hZ u (mem_zParts.2 ⟨Q, hQ, hQx, hQz⟩) hu0
  omega

section Bounds

variable {S : StabCode ι}
    (hT : ∀ ψ ∈ S.codeSpace, (Clifford.transversalT ι) *ᵥ ψ ∈ S.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ S.codeSpace, ((Clifford.transversalT ι) ^ 4) *ᵥ ψ = c • ψ)
    (h0 : ZFixed S 0)

include hT hNC h0 in
/-- **Stabilizer codes, distance 5: at least 33 qubits.** -/
theorem thirtyThree_le_card_of_stab (hd : S.DistGE 5)
    (hZ : ∀ u ∈ zParts S, u ≠ 0 → 5 ≤ hammingNorm u) : 33 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_xParts hT hNC h0 (by norm_num) hd hZ
  exact thirtyThree_le_card h le_rfl

include hT hNC h0 in
/-- **Stabilizer codes, distance 7: at least 50 qubits.** -/
theorem fifty_le_card_of_stab (hd : S.DistGE 7)
    (hZ : ∀ u ∈ zParts S, u ≠ 0 → 7 ≤ hammingNorm u) : 50 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_xParts hT hNC h0 (by norm_num) hd hZ
  exact fifty_le_card h le_rfl

include hT hNC h0 in
/-- **Stabilizer codes, distance 5: at least 49 qubits**, for Z-type stabilizers of weight at
least 5. -/
theorem fortyNine_le_card_of_stab (hd : S.DistGE 5)
    (hZ : ∀ u ∈ zParts S, u ≠ 0 → 5 ≤ hammingNorm u) : 49 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_xParts hT hNC h0 (by norm_num) hd hZ
  exact fortyNine_le_card h le_rfl fun u hu _ hu0 =>
    three_le_of_mem_dual (by norm_num) hd hZ u hu hu0

include hT hNC h0 in
/-- **Stabilizer codes, distance 7: at least 77 qubits**, for Z-type stabilizers of weight at
least 7. -/
theorem seventySeven_le_card_of_stab (hd : S.DistGE 7)
    (hZ : ∀ u ∈ zParts S, u ≠ 0 → 7 ≤ hammingNorm u) : 77 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_xParts hT hNC h0 (by norm_num) hd hZ
  exact seventySeven_le_card h le_rfl fun u hu _ hu0 =>
    three_le_of_mem_dual (by norm_num) hd hZ u hu hu0

end Bounds

end TransversalT
