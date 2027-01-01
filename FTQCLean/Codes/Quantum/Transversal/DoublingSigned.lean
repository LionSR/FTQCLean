/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.Doubling
import FTQCLean.Codes.Quantum.Distillation.MagicFactories

/-!
# The doubling map with signed transversal `T`

A transversal gate `⊗_q T^{±1}` with signs `sgn : ι → Bool` (`Clifford.transversalSignedT`, `T`
where `sgn q = true` and `T†` where `sgn q = false`) multiplies `|x⟩` by an eighth root of unity
of the signed weight `signedWeight sgn x = ∑_{x_q = 1} ±1`. This file extends
`FTQCLean.Codes.Quantum.Transversal.Doubling` to signed weights, as in Jain and Albert
(arXiv:2408.12752, Theorem II.1, with `|M⁺| - |M⁻|`).

A *signed triply-even input* (`IsSTE S d sgn`) is a binary code `S` whose words have signed
weight divisible by `8`, with the distance conditions of `Doubling.IsTE`. The doubled code
`Doubling.double C S` with signs `a` on the first copy of `C`, `b` on the second and `sgn` on
`S` (`dsgn a b sgn`) is again a signed triply-even input, of distance `min(d_sd, d_te + 2)`,
whenever `8 ∣ (±1)_b n_sd + signedWeight sgn 1` (`isSTE_double`). On such a code
`Clifford.transversalSignedT sgn` preserves the code space and multiplies `|1_L⟩` by
`phase8 (signedWeight sgn 1)` relative to `|0_L⟩` (`transversalSignedT_logical`).
-/

open Finset Matrix

namespace Doubling

open TransversalCliffordLength (mem_sup_one_iff)

section Signed

variable {ι : Type*} [Fintype ι]

theorem val_eq_ite (a : F2) : ((a.val : ℕ) : ℤ) = if a ≠ 0 then 1 else 0 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rfl

theorem signedWeight_const (b : Bool) (x : ι → F2) :
    signedWeight (fun _ => b) x = F2.boolSpin ℤ b * hammingNorm x := by
  simp only [signedWeight, weightedSum, ← Finset.mul_sum, hammingNorm, Finset.card_filter,
    Nat.cast_sum, val_eq_ite]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> rfl

theorem signedWeight_one_add (sgn : ι → Bool) (x : ι → F2) :
    signedWeight sgn (1 + x) = signedWeight sgn 1 - signedWeight sgn x := by
  simp only [signedWeight, weightedSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases F2.eq_zero_or_eq_one (x q) with h | h <;>
    simp only [Pi.add_apply, Pi.one_apply, h, add_zero, show ((1 : F2) + 1) = 0 from rfl,
      show (1 : F2).val = 1 from rfl, show (0 : F2).val = 0 from rfl] <;> push_cast <;> ring

theorem signedWeight_sumElim {α β : Type*} [Fintype α] [Fintype β] (s : α → Bool) (t : β → Bool)
    (f : α → F2) (g : β → F2) :
    signedWeight (Sum.elim s t) (Sum.elim f g) = signedWeight s f + signedWeight t g := by
  simp only [signedWeight, weightedSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

end Signed

/-- A signed triply-even input of distance `d`: a binary code `S` whose words have signed weight
divisible by `8`, with `1 ∉ S`, such that every word of `1 + S` and every odd-weight word of `S^⊥`
has weight at least `d`. -/
structure IsSTE {β : Type*} [Fintype β] (S : LinearCode F2 β) (d : ℕ) (sgn : β → Bool) :
    Prop where
  eight_dvd : ∀ s ∈ S, (8 : ℤ) ∣ signedWeight sgn s
  one_notMem : (1 : β → F2) ∉ S
  xdist : ∀ v : β → F2, 1 + v ∈ S → d ≤ hammingNorm v
  zdist : ∀ z ∈ S.dual, hammingNorm z % 2 = 1 → d ≤ hammingNorm z

/-- A triply-even input is a signed triply-even input with all signs `true`. -/
theorem IsTE.isSTE {β : Type*} [Fintype β] {S : LinearCode F2 β} {d : ℕ} (h : IsTE S d) :
    IsSTE S d (fun _ => true) where
  eight_dvd s hs := by
    rw [signedWeight_true]
    exact_mod_cast h.eight_dvd s hs
  one_notMem := h.one_notMem
  xdist := h.xdist
  zdist := h.zdist

/-- The signs on the doubled code: `a` on the first copy, `b` on the second, `sgn` on the rest. -/
def dsgn {α β : Type*} (a b : Bool) (sgn : β → Bool) : α ⊕ (α ⊕ β) → Bool :=
  Sum.elim (fun _ => a) (Sum.elim (fun _ => b) sgn)

section Double

variable {α β : Type*} [Fintype α] [Fintype β]

theorem signedWeight_split (a b : Bool) (sgn : β → Bool) (v : α ⊕ (α ⊕ β) → F2) :
    signedWeight (dsgn a b sgn) v = F2.boolSpin ℤ a * hammingNorm (pA v) +
      F2.boolSpin ℤ b * hammingNorm (pB v) + signedWeight sgn (pC v) := by
  have hv : v = Sum.elim (pA v) (Sum.elim (pB v) (pC v)) := by
    funext i
    rcases i with x | x | x <;> rfl
  conv_lhs => rw [hv]
  rw [dsgn, signedWeight_sumElim, signedWeight_sumElim, signedWeight_const, signedWeight_const,
    add_assoc]

/-- **The signed doubling theorem.** Doubling a self-dual input of distance `d_sd` (on `n_sd`
qubits) and a signed triply-even input of distance `d_te` with signs `a`, `b` on the two copies,
when `8 ∣ (±1)_b n_sd + signedWeight sgn 1`, gives a signed triply-even input of distance
`min(d_sd, d_te + 2)`. -/
theorem isSTE_double {C : LinearCode F2 α} {S : LinearCode F2 β} {sgn : β → Bool}
    {ds dt d : ℕ} (hC : IsSD C ds) (hS : IsSTE S dt sgn) (a b : Bool)
    (hcond : (8 : ℤ) ∣ F2.boolSpin ℤ b * Fintype.card α + signedWeight sgn 1)
    (hd1 : d ≤ ds) (hd2 : d ≤ dt + 2) :
    IsSTE (double C S) d (dsgn a b sgn) where
  eight_dvd := by
    rintro v ⟨hA, e, hB, hCm⟩
    rw [signedWeight_split]
    have h4 := hC.four_dvd _ hA
    rcases F2.eq_zero_or_eq_one e with rfl | rfl
    · rw [zero_smul, add_zero] at hB hCm
      rw [hB]
      have h8 := hS.eight_dvd _ hCm
      obtain ⟨t, ht⟩ := h4
      rw [ht]
      cases a <;> cases b <;> simp only [F2.boolSpin_true, F2.boolSpin_false] <;> push_cast <;>
        omega
    · rw [one_smul] at hB hCm
      rw [add_comm (pC v)] at hCm
      have h8 := hS.eight_dvd _ hCm
      have hc := signedWeight_one_add sgn (pC v)
      have h1 := hammingNorm_one_add_add_hammingNorm (pA v)
      rw [hB, add_comm (pA v)]
      have hB' : (hammingNorm (1 + pA v) : ℤ) = Fintype.card α - hammingNorm (pA v) := by omega
      rw [hB']
      obtain ⟨t, ht⟩ := h4
      rw [ht] at hB' ⊢
      cases a <;> cases b <;> simp only [F2.boolSpin_true, F2.boolSpin_false] at hcond ⊢ <;>
        push_cast at hcond hB' ⊢ <;> omega
  one_notMem h := hC.one_notMem h.1
  xdist := by
    rintro v ⟨hA, e, hB, hCm⟩
    rw [pA_add, pA_one] at hA
    have hdA := hC.dist _ hA
    have hall : ds ≤ Fintype.card α := by
      have h1 := hC.dist 1 (by rw [F2.vec_add_self]; exact C.zero_mem)
      have h0 := hammingNorm_one_add_add_hammingNorm (0 : α → F2)
      rw [add_zero, hammingNorm_zero, add_zero] at h0
      omega
    rw [hammingNorm_split]
    rcases F2.eq_zero_or_eq_one e with rfl | rfl
    · omega
    · rw [pB_add, pA_add, pB_one, pA_one] at hB
      have hB' := add_one_eq _ _ hB
      have h1 := hammingNorm_one_add_add_hammingNorm (pA v)
      rw [hB']
      omega
  zdist := by
    intro z hz hodd
    rw [LinearCode.mem_dual] at hz
    have hw : pA z + pB z ∈ C.dual := by
      rw [LinearCode.mem_dual]
      intro c hc
      have hmem : (Sum.elim c (Sum.elim c 0) : α ⊕ (α ⊕ β) → F2) ∈ double C S :=
        ⟨hc, 0, by rw [zero_smul, add_zero]; rfl, by rw [zero_smul, add_zero]; exact S.zero_mem⟩
      have h := hz _ hmem
      rw [dotProduct_split] at h
      change c ⬝ᵥ pA z + c ⬝ᵥ pB z + (0 : β → F2) ⬝ᵥ pC z = 0 at h
      rwa [zero_dotProduct, add_zero, ← dotProduct_add] at h
    have hzC : pC z ∈ S.dual := by
      rw [LinearCode.mem_dual]
      intro s hs
      have hmem : (Sum.elim 0 (Sum.elim 0 s) : α ⊕ (α ⊕ β) → F2) ∈ double C S :=
        ⟨C.zero_mem, 0, by rw [zero_smul, add_zero]; rfl, by rw [zero_smul, add_zero]; exact hs⟩
      have h := hz _ hmem
      rw [dotProduct_split] at h
      change (0 : α → F2) ⬝ᵥ pA z + (0 : α → F2) ⬝ᵥ pB z + s ⬝ᵥ pC z = 0 at h
      rwa [zero_dotProduct, zero_dotProduct, zero_add, zero_add] at h
    have hBC : (hammingNorm (pB z) + hammingNorm (pC z)) % 2 = 0 := by
      have hmem : (Sum.elim 0 (Sum.elim 1 1) : α ⊕ (α ⊕ β) → F2) ∈ double C S := by
        refine ⟨C.zero_mem, 1, by funext a; simp [pA, pB], ?_⟩
        rw [one_smul]
        change (1 : β → F2) + 1 ∈ S
        rw [F2.vec_add_self]
        exact S.zero_mem
      have h := hz _ hmem
      rw [dotProduct_split] at h
      change (0 : α → F2) ⬝ᵥ pA z + (1 : α → F2) ⬝ᵥ pB z + (1 : β → F2) ⬝ᵥ pC z = 0 at h
      rw [zero_dotProduct, zero_add, one_dotProduct, one_dotProduct, ← Nat.cast_add,
        ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff'] at h
      omega
    rw [hammingNorm_split] at hodd ⊢
    have hpar := hammingNorm_add_mod_two (pA z) (pB z)
    have htri := hammingNorm_add_le (pA z) (pB z)
    rw [hC.dual_eq] at hw
    rcases mem_sup_one_iff.1 hw with hw | hw
    · have h4 := hC.four_dvd _ hw
      have hCodd : hammingNorm (pC z) % 2 = 1 := by omega
      have := hS.zdist _ hzC hCodd
      omega
    · have := hC.dist _ hw
      omega

end Double

/-! ### Signed transversal `T` -/

section ToCSS

variable {β : Type*} [Fintype β] {S : LinearCode F2 β} {sgn : β → Bool}

theorem xDistGE_toCSS_of_isSTE {d : ℕ} (h : IsSTE S d sgn) : (toCSS S).XDistGE d := by
  intro x hx hlt
  rcases mem_sup_one_iff.1 (mem_dual_C_Z_toCSS.1 hx) with hx | hx
  · exact hx
  · exact absurd (h.xdist x hx) (not_le.2 hlt)

theorem zDistGE_toCSS_of_isSTE {d : ℕ} (h : IsSTE S d sgn) : (toCSS S).ZDistGE d := by
  intro z hz hlt
  change z ∈ (S ⊔ _).dual
  rw [mem_dual_sup_one_iff]
  refine ⟨hz, ?_⟩
  by_contra hne
  exact absurd (h.zdist z hz (by omega)) (not_le.2 hlt)

/-- On `S ⊕ ⟨1⟩`, the signed weight mod `8` is constant on cosets of `S`. -/
theorem signedWeight_add_mod_eight (h8 : ∀ s ∈ S, (8 : ℤ) ∣ signedWeight sgn s) {u s : β → F2}
    (hu : u ∈ S ⊔ Submodule.span F2 {(1 : β → F2)}) (hs : s ∈ S) :
    ((signedWeight sgn (u + s) : ℤ) : ZMod 8) = (signedWeight sgn u : ZMod 8) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rcases mem_sup_one_iff.1 hu with hu | hu
  · have h1 := h8 _ (S.add_mem hu hs)
    have h2 := h8 _ hu
    omega
  · have h1 := h8 _ (S.add_mem hu hs)
    have h2 := h8 _ hu
    have e1 := signedWeight_one_add sgn (u + s)
    have e2 := signedWeight_one_add sgn u
    rw [← add_assoc] at e1
    omega

variable [DecidableEq β]

/-- **Signed transversal `T` on coset states.** -/
theorem transversalSignedT_mulVec_cosetState (h8 : ∀ s ∈ S, (8 : ℤ) ∣ signedWeight sgn s)
    {u : β → F2} (hu : u ∈ (toCSS S).C_Z.dual) :
    Clifford.transversalSignedT sgn *ᵥ (toCSS S).cosetState u =
      (Complex.exp ((Clifford.signedTGlobalAngle sgn : ℂ) * Complex.I) *
        phase8 (signedWeight sgn u : ZMod 8)) • (toCSS S).cosetState u := by
  have hu' := mem_dual_C_Z_toCSS.1 hu
  rw [Clifford.transversalSignedT_eq_diagonal]
  funext t
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  simp only [CSSCode.cosetState]
  split_ifs with ht
  · have hmod := signedWeight_add_mod_eight h8 hu' ht
    rw [show u + (t - u) = t by abel] at hmod
    rw [hmod]
  · simp

/-- **Signed transversal `T` preserves the code space.** -/
theorem map_codeSpace_transversalSignedT (h8 : ∀ s ∈ S, (8 : ℤ) ∣ signedWeight sgn s)
    {ψ : (β → F2) → ℂ} (hψ : ψ ∈ (toCSS S).toStabCode.codeSpace) :
    Clifford.transversalSignedT sgn *ᵥ ψ ∈ (toCSS S).toStabCode.codeSpace := by
  rw [← CSSCode.span_cosetState_eq_codeSpace] at hψ ⊢
  have hle : Submodule.span ℂ ((toCSS S).cosetState '' ((toCSS S).C_Z.dual : Set (β → F2))) ≤
      (Submodule.span ℂ ((toCSS S).cosetState '' ((toCSS S).C_Z.dual : Set (β → F2)))).comap
        (Matrix.mulVecLin (Clifford.transversalSignedT sgn)) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply,
      transversalSignedT_mulVec_cosetState h8 hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  exact hle hψ

/-- **Signed transversal `T` acts as logical `T`** when `signedWeight sgn 1 ≡ 1 (mod 8)`: up to a
global phase it fixes `|0_L⟩` and multiplies `|1_L⟩` by `phase8 1 = e^{i π / 4}`. -/
theorem transversalSignedT_logical (h8 : ∀ s ∈ S, (8 : ℤ) ∣ signedWeight sgn s)
    (h1 : ((signedWeight sgn 1 : ℤ) : ZMod 8) = 1) :
    Clifford.transversalSignedT sgn *ᵥ (toCSS S).cosetState 0 =
        Complex.exp ((Clifford.signedTGlobalAngle sgn : ℂ) * Complex.I) •
          (toCSS S).cosetState 0 ∧
      Clifford.transversalSignedT sgn *ᵥ (toCSS S).cosetState 1 =
        (Complex.exp ((Clifford.signedTGlobalAngle sgn : ℂ) * Complex.I) * phase8 1) •
          (toCSS S).cosetState 1 := by
  refine ⟨?_, ?_⟩
  · rw [transversalSignedT_mulVec_cosetState h8 (Submodule.zero_mem _)]
    simp [signedWeight, weightedSum]
  · rw [transversalSignedT_mulVec_cosetState h8 one_mem_dual_C_Z, h1]

end ToCSS

end Doubling
