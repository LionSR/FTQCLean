/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MemoryProtectedRank
import FTQCLean.FT.MemorySphere
import FTQCLean.FT.Noise.SharpAlternatives
import FTQCLean.Stabilizer.SilentMillion

/-!
# A finite separation between accepting every run and allowing flags

One million physical sites per block, one million block-rounds,
site rate `10⁻¹⁰` and silent error target `2⁻¹¹`. With a flag,
exactly 24 independent checks are necessary and sufficient.
The probability of a flag or silent error combined is below
`1/200`. Requiring an answer every time at error target `2⁻¹¹`
requires at least 42 checks. All statements concern ideal
syndrome measurements, with locally stochastic Pauli faults.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count QHBCrude

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Nonempty J] [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε : ℝ}
  {block : J → B} {t : ℕ}

/-- A multiplicative form of partial packing for the sparse regime.
A decoder required to answer must assign enough syndromes to the
good labeled words, allowing only the discarded support mass. -/
theorem Reliable.power_packing (h : Reliable S M block p ε) (hm : S.IsGeneratedBy M)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (he₀ : 0 ≤ ε) (ht : t ≤ S.numLogical)
    (hl : p * (S.numLogical - (t : ℝ) + 1) < 1) :
    Fintype.card J * p ^ t * (3 ^ t * (S.numLogical.choose t : ℝ) - 2 ^ S.rank) ≤
      ε * 3 ^ t := by
  have hh := h.layer_packing hm hp hp' he he₀ ht
  rw [sharp_eq_choose ht hp hp' hl, w, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hh
  apply le_of_mul_le_mul_right _ (by exact_mod_cast Nat.choose_pos ht :
    0 < (S.numLogical.choose t : ℝ))
  linarith only [hh]

namespace Million

noncomputable def siteRate : ℝ := 1 / 10 ^ 10

noncomputable def target : ℝ := 1 / 2048

/-- The exact minimax rank, using a necessary pair budget and
a sufficient one falling in the same rank interval. -/
theorem exact_rank : protectedRank 1000000 siteRate (target / 1000000) = 24 := by
  have hh : (1000000 : ℕ).choose 3 = 166666166667000000 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos 3)
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    decide +kernel
  apply le_antisymm
  · refine (protectedRank_upper (b := 31249500000) ?_).trans_eq
      (silentRank_million_24 le_rfl (by decide))
    rw [hh]
    norm_num [siteRate, target]
  rw [← silentRank_million_24 (b := 200601778130) (by decide) le_rfl]
  apply protectedRank_lower <;> norm_num [siteRate, target]

/-- A single code, basis and joint decision rule certified against
all noise laws, including a separate charge for rejected runs. -/
theorem achieve (block : J → B) (hj : Fintype.card J = 1000000) :
    ∃ (S : StabCode (Fin 1000000)) (M : Fin S.rank → Pauli (Fin 1000000)), ∃ Q A,
      S.rank = 24 ∧ S.numLogical = 999976 ∧ S.IsBasis M ∧ Admits S M block 1 Q A ∧
      EventBudget (CanSlip S M block Q A) siteRate target ∧
      EventBudget (fun U => CanFlag M A U ∨ CanSlip S M block Q A U) siteRate (1 / 200) := by
  have he₀ : 0 ≤ target := by norm_num [target]
  have he : target < 1 := by norm_num [target]
  have hr : protectedRank 1000000 siteRate (target / Fintype.card J) = 24 := by
    rw [hj, Nat.cast_ofNat, exact_rank]
  obtain ⟨S, M, hs, hm, hh⟩ := (protectedRank_iff block he₀ he).mp hr.le
  have h₁ := hh.rank hm.isGeneratedBy he
  obtain ⟨Q, A, ha, ht⟩ := hh
  have hk := S.rank_add_numLogical
  rw [Fintype.card_fin] at hk
  refine ⟨S, M, Q, A, by omega, by omega, hm, ha, ht, fun w hw =>
    (ha.total siteRate w hw).trans ?_⟩
  rw [hj, Fintype.card_fin, Nat.choose_two_right]
  norm_num [siteRate]

/-- No code with fewer independent checks meets this target
with flags, even given an arbitrary generating family. -/
theorem necessary {S : StabCode (Fin 1000000)} {M : κ → Pauli (Fin 1000000)}
    (hj : Fintype.card J = 1000000) (hm : S.IsGeneratedBy M)
    (h : Protected S M block 1 siteRate target) : 24 ≤ S.rank := by
  have := h.rank hm (by norm_num [target])
  rwa [hj, Nat.cast_ofNat, exact_rank] at this

/-- If a flag is also charged as failure, the lower bound jumps
to 42 independent checks at the same site rate and target. -/
theorem always_answer {S : StabCode (Fin 1000000)} {M : κ → Pauli (Fin 1000000)}
    (hj : Fintype.card J = 1000000) (hm : S.IsGeneratedBy M)
    (h : Reliable S M block siteRate target) : 42 ≤ S.rank := by
  by_contra! hr
  have hk := S.rank_add_numLogical
  rw [Fintype.card_fin] at hk
  have h₁ : 999959 ≤ S.numLogical := by omega
  have h₂ : (S.numLogical : ℝ) ≤ 1000000 := by exact_mod_cast (show S.numLogical ≤ 1000000 by omega)
  have hh := h.power_packing hm (t := 2) (by norm_num [siteRate]) (by norm_num [siteRate])
    (by norm_num [target]) (by norm_num [target]) (by omega) (by
      norm_num [siteRate]
      linarith)
  have hu : (2 : ℝ) ^ S.rank ≤ 2 ^ 41 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hl : ((999959 : ℕ).choose 2 : ℝ) ≤ S.numLogical.choose 2 :=
    Nat.cast_le.mpr (Nat.choose_le_choose _ h₁)
  rw [show (999959 : ℕ).choose 2 = 499958500861 by rw [Nat.choose_two_right], Nat.cast_ofNat] at hl
  rw [hj, Nat.cast_ofNat, siteRate, target] at hh
  linarith only [hh, hl, hu]

end Million

end StabCode.Memory
