/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.T177
import FTQCLean.Codes.Quantum.TransversalT.SplitProjLength7

/-!
# The doubling chain against the length bounds

The doubling chain of `Codes/Quantum/Transversal/T177.lean` (Jain–Albert, arXiv:2408.12752) gives
CSS codes with transversal `T` of lengths 15, 49, 95 and 177 and distances 3, 5, 7 and 9. This file
shows that they satisfy the hypotheses of the length bounds, including the absence of Z stabilizers
of weight 1 or 2 (`NoWeightTwo`, kept by doubling: `noWeightTwo_double`).

* `fortyNine_exact`: at distance 5 the minimum length is exactly 49, for CSS codes with transversal
  `T` and no Z stabilizer of weight 1 or 2 (`fortyNine_le_card` and the code `S49`).
* `seventySeven_le_and_ninetyFive`: at distance 7 the minimum lies between 77
  (`seventySeven_le_card`) and 95 (the code `S95`). The gap is open.

The Bravyi–Haah matrix gives a second 49-qubit witness (`BH49.lean`).
-/

open Finset Matrix Doubling

namespace TransversalT.DoublingExact

open TransversalCliffordLength (mem_sup_one_iff)

/-- No word of weight 2 in `S^⊥`: the columns of a generator matrix of `S + ⟨1⟩` are distinct. -/
def NoWeightTwo {β : Type*} [Fintype β] (S : LinearCode F2 β) : Prop :=
  ∀ u ∈ S.dual, hammingNorm u ≠ 2

theorem hammingNorm_add_le' {ι : Type*} [Fintype ι] (x y : ι → F2) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  have h := hammingDist_triangle x 0 y
  rw [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm] at h
  have : -x + y = x + y := by
    funext i
    simp only [Pi.neg_apply, Pi.add_apply, ZMod.neg_eq_self_mod_two]
  rwa [this] at h

section
variable {α β : Type*}

@[simp] theorem pA_elim (x y : α → F2) (w : β → F2) : pA (Sum.elim x (Sum.elim y w)) = x := rfl
@[simp] theorem pB_elim (x y : α → F2) (w : β → F2) : pB (Sum.elim x (Sum.elim y w)) = y := rfl
@[simp] theorem pC_elim (x y : α → F2) (w : β → F2) : pC (Sum.elim x (Sum.elim y w)) = w := rfl
end

theorem noWeightTwo_bot : NoWeightTwo (⊥ : LinearCode F2 Unit) := fun u _ h => by
  have := hammingNorm_le_card_fintype (x := u)
  simp at this
  omega

/-- **Doubling keeps `NoWeightTwo`.** -/
theorem noWeightTwo_double {α β : Type*} [Fintype α] [Fintype β] {C : LinearCode F2 α}
    {S : LinearCode F2 β} {ds : ℕ} (hC : IsSD C ds) (hds : 3 ≤ ds) (hP : NoWeightTwo S) :
    NoWeightTwo (double C S) := by
  intro z hz hw
  have h1 : pA z + pB z ∈ C.dual := LinearCode.mem_dual.2 fun c hc => by
    have hv : (Sum.elim c (Sum.elim c 0) : α ⊕ (α ⊕ β) → F2) ∈ double C S :=
      ⟨by simpa using hc, 0, by simp, by simp⟩
    have := LinearCode.mem_dual.1 hz _ hv
    rw [dotProduct_split] at this
    simpa [dotProduct_add] using this
  have h2 : pC z ∈ S.dual := LinearCode.mem_dual.2 fun s hs => by
    have hv : (Sum.elim 0 (Sum.elim 0 s) : α ⊕ (α ⊕ β) → F2) ∈ double C S :=
      ⟨by simp, 0, by simp, by simpa using hs⟩
    have := LinearCode.mem_dual.1 hz _ hv
    rw [dotProduct_split] at this
    simpa using this
  have h3 : (hammingNorm (pB z) + hammingNorm (pC z)) % 2 = 0 := by
    have hv : (Sum.elim 0 (Sum.elim 1 1) : α ⊕ (α ⊕ β) → F2) ∈ double C S :=
      ⟨by rw [pA_elim]; exact C.zero_mem, 1, by rw [pB_elim, pA_elim, zero_add, one_smul],
        by rw [pC_elim, one_smul, F2.vec_add_self]; exact S.zero_mem⟩
    have := LinearCode.mem_dual.1 hz _ hv
    rw [dotProduct_split] at this
    simp only [pA_elim, pB_elim, pC_elim, zero_dotProduct, zero_add] at this
    rw [Doubling.one_dotProduct, Doubling.one_dotProduct, ← Nat.cast_add, ← Nat.cast_zero,
      ZMod.natCast_eq_natCast_iff'] at this
    exact this
  have hsplit := hammingNorm_split z
  rcases Nat.lt_or_ge (hammingNorm (pC z)) 2 with hc | hc
  · have hle := hammingNorm_add_le' (pA z) (pB z)
    by_cases hw0 : pA z + pB z = 0
    · have hAB : pA z = pB z := by
        have := congrArg (· + pB z) hw0
        simpa [add_assoc, F2.vec_add_self] using this
      rw [hAB] at hsplit
      omega
    · have hpos := hammingNorm_pos_iff.2 hw0
      rcases mem_sup_one_iff.1 (hC.dual_eq ▸ h1) with hm | hm
      · have := hC.four_dvd _ hm
        omega
      · have := hC.dist _ hm
        omega
  · exact hP _ h2 (by omega)

section

variable {β : Type*} [Fintype β] {S : LinearCode F2 β} {d r : ℕ}

/-- A triply-even input is the X-stabilizer code of a CSS code with transversal `T`
(`IsTransversalTCode`), with logical X operator the all-ones word. -/
theorem isTransversalTCode_of_isTE (h : IsTE S d) (hn : Fintype.card β % 8 = r)
    (hr : r % 2 = 1) : IsTransversalTCode S 1 r d where
  weight_D := fun a ha => Nat.mod_eq_zero_of_dvd (h.eight_dvd a ha)
  weight_coset := fun a ha => by
    have h1 := hammingNorm_one_add_add_hammingNorm a
    obtain ⟨k, hk⟩ := h.eight_dvd a ha
    omega
  odd := hr
  xDist := fun a ha => h.xdist (1 + a) (by rwa [← add_assoc, F2.vec_add_self, zero_add])
  zDist := fun u hu hxu => by
    rw [Ne, Doubling.one_dotProduct_eq_zero_iff] at hxu
    exact h.zdist u hu (by omega)

/-- With `NoWeightTwo`, no nonzero `u ∈ S^⊥` with `1 · u = 0` has weight 1 or 2. -/
theorem three_le_of_noWeightTwo (hP : NoWeightTwo S) :
    ∀ u ∈ S.dual, (1 : β → F2) ⬝ᵥ u = 0 → u ≠ 0 → 3 ≤ hammingNorm u := by
  intro u hu h1 hu0
  rw [Doubling.one_dotProduct_eq_zero_iff] at h1
  have := hammingNorm_pos_iff.2 hu0
  have := hP u hu
  omega

end

open TransversalT177 in
theorem noWeightTwo_S15 : NoWeightTwo S15 := noWeightTwo_double sd7 le_rfl noWeightTwo_bot

open TransversalT177 in
theorem noWeightTwo_S49 : NoWeightTwo S49 :=
  noWeightTwo_double sd17 (by norm_num) noWeightTwo_S15

open TransversalT177 in
theorem noWeightTwo_S95 : NoWeightTwo S95 :=
  noWeightTwo_double sd23 (by norm_num) noWeightTwo_S49

open TransversalT177 in
/-- **Distance 5: the minimum is exactly 49.** Every CSS code with transversal `T`
(`IsTransversalTCode`), distance at least 5 and no Z stabilizer of weight 1 or 2 has at least 49
qubits, and the doubled code `S49` (Steane code doubled with the 17-qubit color code) has 49. -/
theorem fortyNine_exact :
    (∀ (ι : Type) [Fintype ι] (D : LinearCode (ZMod 2) ι) (x : ι → ZMod 2) (r d : ℕ),
      IsTransversalTCode D x r d → 5 ≤ d →
      (∀ u ∈ D.dual, x ⬝ᵥ u = 0 → u ≠ 0 → 3 ≤ hammingNorm u) → 49 ≤ Fintype.card ι) ∧
    Fintype.card Q49 = 49 ∧ IsTransversalTCode S49 1 1 5 ∧
    (∀ u ∈ S49.dual, (1 : Q49 → F2) ⬝ᵥ u = 0 → u ≠ 0 → 3 ≤ hammingNorm u) :=
  ⟨fun _ _ _ _ _ _ h hd hZ => fortyNine_le_card h hd hZ, card49,
    isTransversalTCode_of_isTE te49 (by rw [card49]) rfl,
    three_le_of_noWeightTwo noWeightTwo_S49⟩

open TransversalT177 in
/-- **Distance 7: the minimum lies in `[77, 95]`.** Every such code with distance at least 7 has
at least 77 qubits, and the doubled code `S95` (doubling `S49` with the Golay code) has 95. The
gap `77 ≤ n ≤ 95` is open. -/
theorem seventySeven_le_and_ninetyFive :
    (∀ (ι : Type) [Fintype ι] (D : LinearCode (ZMod 2) ι) (x : ι → ZMod 2) (r d : ℕ),
      IsTransversalTCode D x r d → 7 ≤ d →
      (∀ u ∈ D.dual, x ⬝ᵥ u = 0 → u ≠ 0 → 3 ≤ hammingNorm u) → 77 ≤ Fintype.card ι) ∧
    Fintype.card Q95 = 95 ∧ IsTransversalTCode S95 1 7 7 ∧
    (∀ u ∈ S95.dual, (1 : Q95 → F2) ⬝ᵥ u = 0 → u ≠ 0 → 3 ≤ hammingNorm u) :=
  ⟨fun _ _ _ _ _ _ h hd hZ => seventySeven_le_card h hd hZ, card95,
    isTransversalTCode_of_isTE te95 (by rw [card95]) rfl,
    three_le_of_noWeightTwo noWeightTwo_S95⟩

end TransversalT.DoublingExact
