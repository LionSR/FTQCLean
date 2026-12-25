/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.Enumerators

/-!
# Split weight enumerators

For a set `W` of `w` coordinates, write `wt_W a` and `wt_{W^c} a` for the weights of `a` inside
and outside `W` (`wtIn`, `wtOut`). The split MacWilliams identity (`sum_split_krawtchouk`) is

  `∑_{a ∈ D} K^{(w)}_s(wt_W a) K^{(n-w)}_t(wt_{W^c} a)
    = |D| · #{b ∈ D^⊥ : wt_W b = s, wt_{W^c} b = t}`.

It follows from the product form of the character sum over `b` (`krawtchouk_split`): splitting
`b` into its parts on `W` and on `W^c`, the sum is a product of two binary Krawtchouk sums.
This is the MacWilliams identity for the split weight enumerator of MacWilliams and Sloane
(*The Theory of Error-Correcting Codes*).
-/

open Finset

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of `a` inside `W`. -/
def wtIn (W : Finset ι) (a : ι → ZMod 2) : ℕ := #{i | i ∈ W ∧ a i ≠ 0}

/-- The weight of `a` outside `W`. -/
def wtOut (W : Finset ι) (a : ι → ZMod 2) : ℕ := #{i | i ∉ W ∧ a i ≠ 0}

omit [DecidableEq ι] in
theorem hammingNorm_subtype (p : ι → Prop) [DecidablePred p] (a : ι → ZMod 2) :
    hammingNorm (fun i : {i // p i} => a i) = #{i | p i ∧ a i ≠ 0} := by
  rw [hammingNorm, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext i
  rw [mem_map, mem_filter]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨mem_univ _, j.property, (mem_filter.1 hj).2⟩
  · rintro ⟨-, hi, hai⟩
    exact ⟨⟨i, hi⟩, mem_filter.2 ⟨mem_univ _, hai⟩, rfl⟩

theorem hammingNorm_finset (W : Finset ι) (a : ι → ZMod 2) :
    hammingNorm (fun i : W => a i) = #{i | i ∈ W ∧ a i ≠ 0} := by
  convert hammingNorm_subtype (fun i => i ∈ W) a

theorem wtIn_add_wtOut (W : Finset ι) (a : ι → ZMod 2) :
    wtIn W a + wtOut W a = hammingNorm a := by
  rw [wtIn, wtOut, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  · exact disjoint_filter.2 fun i _ h1 h2 => h2.1 h1.1

omit [Fintype ι] [DecidableEq ι] in
theorem card_subtype_mem (W : Finset ι) : Fintype.card {i // i ∈ W} = #W :=
  Fintype.card_coe W

theorem card_subtype_not_mem (W : Finset ι) :
    Fintype.card {i // i ∉ W} = Fintype.card ι - #W := by
  rw [Fintype.card_subtype_compl, card_subtype_mem]

/-- **Split Krawtchouk identity.** -/
theorem krawtchouk_split (W : Finset ι) (a : ι → ZMod 2) (s t : ℕ) :
    ((krawtchouk 1 #W s (wtIn W a) * krawtchouk 1 (Fintype.card ι - #W) t (wtOut W a) : ℤ) : ℂ) =
      ∑ b : ι → ZMod 2,
        if wtIn W b = s ∧ wtOut W b = t then LinearCode.sgn (a ⬝ᵥ b) else 0 := by
  classical
  set e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ W) (fun _ => ZMod 2)
  have h1 := krawtchouk_eq_sum_sgn (fun i : {i // i ∈ W} => a i) s
  have h2 := krawtchouk_eq_sum_sgn (fun i : {i // i ∉ W} => a i) t
  rw [card_subtype_mem] at h1
  rw [card_subtype_not_mem] at h2
  simp only [hammingNorm_subtype, hammingNorm_finset] at h1 h2
  rw [Int.cast_mul, wtIn, wtOut, h1, h2, sum_filter, sum_filter, sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv e _ _ fun b => ?_).symm
  have hin : wtIn W b = hammingNorm (e b).1 := by
    rw [wtIn, ← hammingNorm_finset]
    rfl
  have hout : wtOut W b = hammingNorm (e b).2 := by
    rw [wtOut, ← hammingNorm_subtype]
    rfl
  have hdot : a ⬝ᵥ b = (fun i : {i // i ∈ W} => a i) ⬝ᵥ (e b).1 +
      (fun i : {i // i ∉ W} => a i) ⬝ᵥ (e b).2 := by
    rw [dotProduct, dotProduct, dotProduct, ← sum_filter_add_sum_filter_not univ (fun i => i ∈ W)]
    congr 1
    · exact sum_subtype _ (by simp) (fun i => a i * b i)
    · exact sum_subtype _ (by simp) (fun i => a i * b i)
  rw [hin, hout, hdot, LinearCode.sgn_add]
  split_ifs <;> simp_all

/-- **Split MacWilliams identity.** For a binary linear code `D` and a set `W` of `w`
coordinates, `∑_{a ∈ D} K^{(w)}_s(wt_W a) K^{(n-w)}_t(wt_{W^c} a) = |D| · #{b ∈ D^⊥ :
wt_W b = s, wt_{W^c} b = t}`. -/
theorem sum_split_krawtchouk (D : LinearCode (ZMod 2) ι) (W : Finset ι) (s t : ℕ) :
    ∑ a ∈ LinearCode.words D, krawtchouk 1 #W s (wtIn W a) *
        krawtchouk 1 (Fintype.card ι - #W) t (wtOut W a) =
      #(LinearCode.words D) *
        #((LinearCode.words D.dual).filter fun b => wtIn W b = s ∧ wtOut W b = t) := by
  classical
  have h : ∑ a ∈ LinearCode.words D, ((krawtchouk 1 #W s (wtIn W a) *
        krawtchouk 1 (Fintype.card ι - #W) t (wtOut W a) : ℤ) : ℂ) =
      (#(LinearCode.words D) : ℂ) *
        #((LinearCode.words D.dual).filter fun b => wtIn W b = s ∧ wtOut W b = t) := by
    simp only [krawtchouk_split]
    rw [sum_comm]
    have : ∀ b : ι → ZMod 2, ∑ a ∈ LinearCode.words D,
        (if wtIn W b = s ∧ wtOut W b = t then LinearCode.sgn (a ⬝ᵥ b) else 0) =
        if wtIn W b = s ∧ wtOut W b = t then
          (if b ∈ D.dual then (#(LinearCode.words D) : ℂ) else 0) else 0 := fun b => by
      by_cases hb : wtIn W b = s ∧ wtOut W b = t
      · simp only [hb, and_self, ↓reduceIte]
        exact LinearCode.sum_sgn_dotProduct D b
      · simp only [hb, ↓reduceIte, sum_const_zero]
    simp only [this]
    rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_filter]
    congr 3
    ext b
    simp [LinearCode.mem_words, and_comm]
  exact_mod_cast h

end TransversalT
