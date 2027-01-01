/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Alphabet
import FTQCLean.Quantum.Code.Qudit.HammingBound
import FTQCLean.Stabilizer.Qudit.PrimePowerCodes
import FTQCLean.Symplectic.ProjectiveGV
import Mathlib.Algebra.IsPrimePow

/-!
# A projective existence test for quantum codes

Strengthening of the Gilbert–Varshamov bound in Gottesman, Section
7.1, after eq. (7.2). Apply symplectic averaging to lines, construct
a Hilbert-space code in either characteristic, then include it in
any physical alphabets of sufficient cardinality.
-/

open Module Finset

namespace QCode

/-- Exact arithmetic test from counting nonzero Pauli errors up to
scaling. Here `w` is the largest detectable weight, so the guaranteed
distance is `w + 1`. -/
def projectiveTest (q n k w : ℕ) : Prop :=
  (quditVolume q w n - 1) * (q ^ (n + k) - q ^ (n - k)) <
    (q - 1) * (q ^ (2 * n) - 1)

instance (q n k w : ℕ) : Decidable (projectiveTest q n k w) := by
  unfold projectiveTest; infer_instance

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {k w : ℕ}

/-- Turn an isotropic check space of the given rank and distance into
a Hilbert-space code, uniformly in the characteristic. -/
theorem exists_code_of_isotropic (hk : k ≤ Fintype.card ι)
    (V : Submodule F (Symp ι F)) (hV : Symp.IsIsotropic V)
    (hd : finrank F V = Fintype.card ι - k)
    (ha : ∀ v ∈ Symp.dual V, Symp.weight v < w + 1 → v ∈ V) :
    ∃ Q : QCode (ι → F), HasParams Q (Fintype.card F ^ k) (w + 1) := by
  obtain ⟨p,hchar⟩ := CharP.exists F
  have : NeZero p := ⟨CharP.char_ne_zero_of_finite F p⟩
  have hp : Fact p.Prime := CharP.char_is_prime_of_pos F p
  let : Algebra (ZMod p) F := ZMod.algebra F p
  rcases hp.out.eq_two_or_odd with he | ho
  · subst p
    open EvenFieldStabCode in
      exact ⟨(ofIsotropicF V hV).codeSpace,by
        rw [finrank_codeSpace_of_isTrue _ (isTrue_ofIsotropicF V hV),numLogicalF,
          rankF_ofIsotropicF,hd,Nat.sub_sub_self hk],by
        rw [distGE_codeSpace_iff,distGE_iff_symp,
          traceDual_hat_of_isTrue _ (isTrue_ofIsotropicF V hV),
          hatF_ofIsotropicF,hat_ofIsotropicF]
        exact fun v hv hw => ha v hv hw⟩
  · have ho : Odd p := Nat.odd_iff.mpr ho
    open FieldStabCode in
      exact ⟨(ofIsotropicF ho V hV).codeSpace,by
        rw [finrank_codeSpace_of_isTrue _ (isTrue_ofIsotropicF ho V hV),numLogicalF,
          rankF_ofIsotropicF,hd,Nat.sub_sub_self hk],by
        rw [distGE_codeSpace_iff,distGE_iff_symp,
          traceDual_hat_of_isTrue _ (isTrue_ofIsotropicF ho V hV),
          hatF_ofIsotropicF,hat_ofIsotropicF]
        exact fun v hv hw => ha v hv hw⟩

/-- Projective Gilbert–Varshamov bound in Hilbert space over any
finite field, including characteristic two. -/
theorem exists_field_of_projective (hk : k ≤ Fintype.card ι)
    (h : projectiveTest (Fintype.card F) (Fintype.card ι) k w) :
    ∃ Q : QCode (ι → F), HasParams Q (Fintype.card F ^ k) (w + 1) := by
  obtain ⟨V,hV,hd,ha⟩ :=
    Symp.exists_isIsotropic_of_projective (K := F) (t := w) hk (by
      unfold projectiveTest quditVolume at h
      simpa only [mul_comm] using h)
  exact exists_code_of_isotropic hk V hV hd ha

end Field

variable {q n k w t : ℕ}

/-- A prime-power alphabet of size `q` suffices at each site. The
physical alphabets may differ across sites. -/
theorem exists_of_projective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hq : IsPrimePow q) (hx : ∀ i, q ≤ Fintype.card (X i)) (hk : k ≤ Fintype.card ι)
    (h : projectiveTest q (Fintype.card ι) k w) :
    ∃ Q : QCode (∀ i, X i), HasParams Q (q ^ k) (w + 1) := by
  obtain ⟨p,m,hp,hm,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  have : Fact p.Prime := ⟨hp⟩
  classical
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p m) = p ^ m := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p m hm.ne']
  obtain ⟨Q,hQ⟩ := exists_field_of_projective (F := GaloisField p m) (w := w) hk (by rwa [hc])
  rw [hc] at hQ
  exact hQ.of_card_le (fun i => hc.le.trans (hx i))

/-- A block of `n` physical registers admits `k` logical registers of
the same size, correcting up to `t` errors. This is an existence
statement for arbitrary subspace codes. -/
def Feasible (q n k t : ℕ) : Prop :=
  ∃ Q : QCode (Fin n → Fin q), HasParams Q (q ^ k) (2 * t + 1)

theorem feasible_of_projective (hq : IsPrimePow q) (hk : k ≤ n)
    (h : projectiveTest q n k (2 * t)) : Feasible q n k t :=
  exists_of_projective (X := fun _ : Fin n => Fin q) hq (by simp) (by simpa) (by simpa)

end QCode
